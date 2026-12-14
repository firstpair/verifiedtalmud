import VerifiedTalmud.Catalog
/-! 80a:13–14. The flags mark fitness on the first day of the Festival and a later day. For Ulla all the days make up for the first, so one unfit on the first is unfit on all. The flags mark having to uproot one’s tent and run, and being willing to do so. No one will comply, so the plan fails in practice. -/
namespace Talmud.UllaAndTheDistantRoad
open Catalog

def paragraph13 : List String := ["קסבר", "עולא", "כולהו", "תשלומין", "דראשון", "נינהו", "דחזי", "בראשון", "חזי", "בכולהו", "וכל", "היכא", "דלא", "חזי", "בראשון", "לא", "חזי", "בכולהו"]
def paragraph14 : List String := ["אמר", "להו", "רב", "נחמן", "זילו", "ואמרו", "ליה", "לעולא", "מאן", "ציית", "דעקר", "סיכיה", "ומשכניה", "ורהיט"]

def words : List String := paragraph13 ++ paragraph14
abbrev fitLater (fitOnFirst laterDay : Bool) : Bool := fitOnFirst
abbrev practical (mustUproot willComply : Bool) : Bool := !mustUproot || willComply

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["קסבר", "עולא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 20).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (f l : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 4 = ["דחזי", "בראשון", "חזי", "בכולהו"]) ∧
    (fitLater f l = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

theorem consequence (w : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 26).take 6 = ["מאן", "ציית", "דעקר", "סיכיה", "ומשכניה", "ורהיט"]) ∧
    (practical true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.UllaAndTheDistantRoad
