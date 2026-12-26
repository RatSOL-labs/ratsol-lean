import Ratsol.Layout.NestedMapping
import Ratsol.Axioms

/-!
# Collision freedom of the entries of mappings inside mappings

The hypotheses about the entries a theorem names do not contradict `MappingSlotsInjective` or each
other, for any list of entries. For every pair of addresses they would: a function that keeps all of
them apart would map `2 ^ 320` pairs to different words.
-/

namespace RatsolTest.Layout

#assert_proved Ratsol.Layout.nestedSlots_satisfiable

end RatsolTest.Layout
