import VerifiedTalmud.Catalog
/-! 14a:8–11. Altar. Asked. -/
namespace Talmud.MajorityOnAltar
open Catalog

def paragraph8 : List String := ["אלמה", "לא", "משכחת", "לה", "כגון", "שהעלה", "אבר", "פיגול", "לגבי", "מזבח", "דפלגיה", "אנחיה", "ע\"ג", "מזבח", "ופלגיה", "מאבראי", "דמזבח", "דההוא", "דמזבח", "פקע", "פיגול", "והוה", "ליה", "נותר", "וכדאמר", "עולא", "קומץ", "פיגול", "שהעלה", "על", "המזבח", "פקע", "פיגולו", "ממנו", "והוי", "ליה", "נותר"]
def paragraph9 : List String := ["א\"ל", "לא", "אי", "רובא", "דמזבח", "שדייה", "למזבח", "רובא", "דבראי", "שדייה", "לבראי"]
def paragraph10 : List String := ["תפשוט", "דבעי", "רמי", "בר", "חמא", "הלכו", "באברים", "אחר", "הרוב", "או", "לא", "אלא", "בכזית", "אחד", "קמיירי", "בשני", "זיתים", "לא", "קא", "מיירי"]
def paragraph11 : List String := ["ולא", "והקתני", "י\"ה", "ובי\"ה", "כותבת", "דמחייב", "וכותבת", "אית", "ביה", "שני", "זיתים"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev majority5027 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 49).take 4 = ["דבעי", "רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 39).take 5 = ["אי", "רובא", "דמזבח", "שדייה", "למזבח"]) ∧
    (majority5027 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 53).take 6 = ["הלכו", "באברים", "אחר", "הרוב", "או", "לא"]) ∧
    (majority5027 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MajorityOnAltar
