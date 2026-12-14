import VerifiedTalmud.Catalog
/-! 17b:4. The flags mark that people are of Gova’ei and that they are foolish; Rav Yehuda names the foolish Gova’ei. The flags mark that no convert ever came from them and that Rav Yehuda’s claim is made. The absence of converts confirms the claim. -/
namespace Talmud.NoConvertFromGovai
open Catalog

def words : List String := ["ופליגא", "דרב", "יהודה", "דאמר", "רב", "יהודה", "מאן", "אבירי", "לב", "גובאי", "טפשאי", "אמר", "רב", "יוסף", "תדע", "דהא", "לא", "איגייר", "גיורא", "מינייהו"]

abbrev stubborn (fromGovai foolish : Bool) : Bool := fromGovai && foolish
abbrev confirmed (noConverts claim : Bool) : Bool := noConverts && claim

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 11).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem textualCase (g f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 6).take 5 = ["מאן", "אבירי", "לב", "גובאי", "טפשאי"]) ∧
    (stubborn g f = true ↔ g = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases f <;> decide

theorem consequence (n c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 14).take 6 = ["תדע", "דהא", "לא", "איגייר", "גיורא", "מינייהו"]) ∧
    (confirmed n c = true ↔ n = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases c <;> decide

end Talmud.NoConvertFromGovai
