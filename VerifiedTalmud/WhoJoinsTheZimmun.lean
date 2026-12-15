import VerifiedTalmud.Catalog
/-! 3a:2–3. The flags mark a group of women and a group of slaves. Each forms a zimmun among themselves. The flags mark that he is a minor and that he knows to whom one blesses. Rav Naḥman (ben Ya’akov): such a minor is counted. -/
namespace Talmud.WhoJoinsTheZimmun
open Catalog

def paragraph2 : List String := ["הכל", "חייבין", "בזימון", "לאתויי", "מאי", "לאתויי", "נשים", "ועבדים", "דתניא", "נשים", "מזמנות", "לעצמן", "ועבדים", "מזמנין", "לעצמן"]
def paragraph3 : List String := ["הכל", "מצטרפין", "לזימון", "לאתויי", "מאי", "לאתויי", "קטן", "היודע", "למי", "מברכין", "דאמר", "רב", "נחמן", "יודע", "למי", "מברכין", "מזמנין", "עליו"]

def words : List String := paragraph2 ++ paragraph3
abbrev ownZimmun (women slaves : Bool) : Bool := women || slaves
abbrev joinsZimmun (minor knowsWhom : Bool) : Bool := !minor || knowsWhom

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 26).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 9).take 6 = ["נשים", "מזמנות", "לעצמן", "ועבדים", "מזמנין", "לעצמן"]) ∧
    (ownZimmun w s = false ↔ w = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 28).take 5 = ["יודע", "למי", "מברכין", "מזמנין", "עליו"]) ∧
    (joinsZimmun true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.WhoJoinsTheZimmun
