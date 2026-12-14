import VerifiedTalmud.Catalog
/-! 101a:11. Whatever is fit for the altar never leaves the altar, so they are not redeemed for upkeep; the first flag marks an unblemished animal, the second consecration for upkeep. He would have retracted; the first flag marks pure items, the second that he heard the baraita. -/
namespace Talmud.UnblemishedForUpkeepNotRedeemed
open Catalog

def words : List String := ["אמר", "רב", "פפא", "אי", "שמיעא", "ליה", "לשמואל", "הא", "דתניא", "המתפיס", "תמימים", "לבדק", "הבית", "אין", "פודין", "אותן", "אלא", "למזבח", "שכל", "הראוי", "למזבח", "אינו", "יוצא", "מידי", "מזבח", "לעולם", "ואף", "על", "גב", "דקדושת", "דמים", "נינהו", "אין", "נפדין", "הואיל", "וטהורים", "הם", "הוה", "הדר", "ביה"]

abbrev redeemable (unblemished forUpkeep : Bool) := !unblemished
abbrev redeemedWhilePure (pure heardBaraita : Bool) := pure && !heardBaraita

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 3 = ["רב", "פפא", "אי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 3 = ["לשמואל", "הא", "דתניא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 5 = ["אין", "פודין", "אותן", "אלא", "למזבח"]) ∧
    (redeemable true u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 4 = ["אי", "שמיעא", "ליה", "לשמואל"]) ∧
    (redeemedWhilePure p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.UnblemishedForUpkeepNotRedeemed
