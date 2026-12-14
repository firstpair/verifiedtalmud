import VerifiedTalmud.Catalog
/-! 14b:2–3. He saw it was pounded very fine, so not with a small mortar; the flags mark a small mortar, pounding the day before and lax servants. Mar Shmuel is taken as the Amora Shmuel, the catalog’s only Mar Shmuel. The husks were bright, so it was fresh; or else Mar Shmuel’s house had lax servants, and he would not eat there regardless. -/
namespace Talmud.PorridgeAtMarShmuels
open Catalog

def paragraph2 : List String := ["רב", "פפי", "אקלע", "לבי", "מר", "שמואל", "אייתי", "ליה", "דייסא", "ולא", "אכל", "ודלמא", "במכתשת", "קטנה", "עבדוה", "דחזייה", "דהוה", "דייק", "טפי"]
def paragraph3 : List String := ["ודלמא", "מאתמול", "עבדוה", "דחזייה", "דהוה", "קליף", "צהריה", "ואי", "בעית", "אימא", "שאני", "בי", "מר", "שמואל", "דאיכא", "פריצותא", "דעבדי:"]

def words : List String := paragraph2 ++ paragraph3
abbrev ateIt (smallMortar madeYesterday laxServants : Bool) : Bool := (smallMortar || madeYesterday) && !laxServants

def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((words.drop 0).take 2 = ["רב", "פפי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 2 = ["מר", "שמואל"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-pappi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 8 = ["ודלמא", "במכתשת", "קטנה", "עבדוה", "דחזייה", "דהוה", "דייק", "טפי"]) ∧
    (ateIt false false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s y : Bool) :
    (inPassage «rav-pappi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 26).take 10 = ["ואי", "בעית", "אימא", "שאני", "בי", "מר", "שמואל", "דאיכא", "פריצותא", "דעבדי:"]) ∧
    (ateIt s y true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases y <;> decide

end Talmud.PorridgeAtMarShmuels
