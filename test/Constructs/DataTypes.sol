// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.39;

// Types of state variables, parameters, return values and local variables.

contract StructStorage {
    struct Point {
        uint256 x;
        uint256 y;
    }

    Point private point;
    uint256 private total;

    function run(uint256 x) external {
        point = Point(x, 1);
        total = x;
    }
}

contract StructInMapping {
    struct Point {
        uint256 x;
        uint256 y;
    }

    mapping(address => Point) private points;
    uint256 private total;

    function run(uint256 x) external {
        points[msg.sender].x = x;
        total = x;
    }
}

contract StructNextToSum {
    struct Point {
        uint256 x;
        uint256 y;
    }

    mapping(address => Point) private points;
    mapping(address => uint256) private shares;
    uint256 private total;

    function run(uint256 y) external {
        require(shares[msg.sender] == 0);
        shares[msg.sender] = 1;
        points[msg.sender].y = y;
        total += 1;
    }
}

contract ReturnedStruct {
    struct Point {
        uint256 x;
        uint256 y;
    }

    struct Box {
        address owner;
        uint64 opened;
        uint256 size;
        Point low;
        Point high;
    }

    mapping(address => Box) private boxes;

    function run(address owner) external view returns (Box memory) {
        return boxes[owner];
    }
}

contract StructMemory {
    struct Point {
        uint256 x;
        uint256 y;
    }

    uint256 private total;

    function run(uint256 a, uint256 b) external {
        Point memory p = Point(a, b);
        p.x = p.y;
        total = p.x;
    }
}

contract StructParameter {
    struct Point {
        uint256 x;
        uint256 y;
    }

    uint256 private total;

    function run(Point calldata p) external {
        total = p.x;
    }
}

contract FixedArrayStorage {
    uint256[3] private values;
    uint256 private total;

    function run(uint256 i, uint256 x) external {
        values[i] = x;
        total = x;
    }
}

contract DynamicArrayStorage {
    uint256[] private values;
    uint256 private total;

    function run(uint256 x) external {
        values.push(x);
        total = x;
    }
}

contract ArrayMemory {
    uint256 private total;

    function run(uint256 a, uint256 b) external {
        uint256[2] memory values = [a, b];
        total = values[1];
    }
}

contract IndexedArrayMemory {
    uint256 private total;

    function run(uint256 a, uint256 b, uint256 i) external {
        uint256[2] memory values = [a, b];
        total = values[i];
    }
}

contract AllocatedArrayMemory {
    uint256 private total;

    function run(uint256 a) external {
        uint256[] memory values = new uint256[](2);
        values[1] = a;
        total = values[1];
    }
}

contract ArrayParameter {
    uint256 private total;

    function run(uint256[] calldata values) external {
        total = values.length;
    }
}

contract StringStorage {
    string private name;
    uint256 private total;

    function run(uint256 x) external {
        name = "name";
        total = x;
    }
}

contract BytesStorage {
    bytes private data;
    uint256 private total;

    function run(uint256 x) external {
        data = "data";
        total = x;
    }
}

contract StringParameter {
    uint256 private total;

    function run(string calldata text) external {
        total = bytes(text).length;
    }
}

contract StringReturn {
    uint256 private total;

    function run(uint256 x) external returns (string memory) {
        total = x;
        return "name";
    }
}

contract EnumStorage {
    enum Phase {
        Open,
        Closed
    }

    Phase private phase;
    uint256 private total;

    function run(uint256 x) external {
        phase = Phase.Closed;
        total = x;
    }
}

contract EnumParameter {
    enum Phase {
        Open,
        Closed
    }

    uint256 private total;

    function run(Phase phase) external {
        total = phase == Phase.Closed ? 1 : 0;
    }
}

contract EnumLocal {
    enum Phase {
        Open,
        Closed
    }

    uint256 private total;

    function run(uint256 x) external {
        Phase phase = Phase(x);
        total = phase == Phase.Closed ? 1 : 0;
    }
}

contract UserDefinedType {
    type Price is uint256;

    Price private price;
    uint256 private total;

    function run(uint256 x) external {
        price = Price.wrap(x);
        total = x;
    }
}

interface IToken {
    function totalSupply() external view returns (uint256);
}

contract ContractType {
    IToken private token;
    uint256 private total;

    function run(uint256 x) external {
        token = IToken(msg.sender);
        total = x;
    }
}

contract ConstantVariable {
    uint256 private constant LIMIT = 100;
    uint256 private total;

    function run(uint256 x) external {
        require(x <= LIMIT);
        total = x;
    }
}

contract ImmutableVariable {
    uint256 private immutable limit = 100;
    uint256 private total;

    function run(uint256 x) external {
        require(x <= limit);
        total = x;
    }
}

contract TransientVariable {
    uint256 private transient seen;
    uint256 private total;

    function run(uint256 x) external {
        seen = x;
        total = x;
    }
}

contract UintKeyMapping {
    mapping(uint256 => uint256) private values;
    uint256 private total;

    function run(uint256 k, uint256 x) external {
        values[k] = x;
        total = x;
    }
}

contract NestedMapping {
    mapping(address => mapping(address => uint256)) private values;
    uint256 private total;

    function run(address a, uint256 x) external {
        values[msg.sender][a] = x;
        total = x;
    }
}

contract BoolMapping {
    mapping(address => bool) private allowed;
    uint256 private total;

    function run(uint256 x) external {
        allowed[msg.sender] = true;
        total = x;
    }
}

contract SeveralReturns {
    uint256 private total;

    function run(uint256 x) external returns (uint256, uint256) {
        total = x;
        return (x, 1);
    }
}

contract NamedReturn {
    uint256 private total;

    function run(uint8 x) external returns (uint256 r) {
        total = x;
        r = total + 1;
    }
}

contract TupleSwap {
    uint256 private other;
    uint256 private total;

    function run() external {
        (total, other) = (other, total);
    }
}

contract DeleteVariable {
    uint256 private total;

    function run() external {
        delete total;
    }
}

// `solc` copies the array to the returned data with a loop that the source does not have.
contract ArrayReturn {
    uint256 private total;

    function run(uint256 x) external returns (uint256[] memory) {
        total = x;
        return new uint256[](2);
    }
}

contract PublicConstant {
    uint256 public constant LIMIT = 100;
    string public constant NAME = "Limited";
    uint256 private total;

    function run(uint256 x) external {
        require(x <= LIMIT);
        total = x;
    }
}
