import VerifiedTalmud.Catalog
/-! 4:3:2. The initial response gives Memsia. The list records responses to the naming question. The attributed reply gives Colonia. Distinct names in the report do not imply two locations. -/
namespace Talmud.TanhumasNameForMotsa
open Catalog

def words : List String := ["הלכה:", "מָהוּא", "מוֹצָא.", "מַמְצִיָיא.", "אָמַא", "רִבִּי", "תַּנְחוּמָא.", "קָלוֹנִיָיא", "הֲוָה", "שְׁמָהּ."]

inductive NameForm where | memsia | colonia deriving DecidableEq
abbrev responses := [NameForm.memsia,.colonia]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tanhuma-b-abba» then decide ((words.drop 5).take 2 = ["רִבִּי", "תַּנְחוּמָא."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-tanhuma-b-abba» = true ∧
     (words.drop 1).take 3 = ["מָהוּא", "מוֹצָא.", "מַמְצִיָיא."]) ∧
    (responses.head? = some .memsia) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-tanhuma-b-abba» = true ∧
     (words.drop 5).take 5 = ["רִבִּי", "תַּנְחוּמָא.", "קָלוֹנִיָיא", "הֲוָה", "שְׁמָהּ."]) ∧
    (responses.drop 1 = [.colonia] ∧ responses.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TanhumasNameForMotsa
