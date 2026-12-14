import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 101a:5–6. Four items are listed; birds alone have inherent sanctity. They lack inherent sanctity, so the reason must be that pure consecrated items are never redeemed; the second flag marks purity. -/
namespace Talmud.WoodFrankincenseAndVesselsUnredeemed
open Catalog

def paragraph5 : List String := ["מותיב", "רב", "הונא", "בר", "מנוח", "העופות", "והעצים", "והלבונה", "וכלי", "שרת", "שנטמאו", "אין", "להן", "פדיון", "שלא", "נאמר", "פדיון", "אלא", "בבהמה", "בשלמא", "עופות", "קדושת", "הגוף", "נינהו", "ולא", "נאמר", "אלא", "בבהמה"]
def paragraph6 : List String := ["אלא", "עצים", "ולבונה", "וכלי", "שרת", "ליפרקו", "אלא", "לאו", "משום", "דטהורין", "בעלמא", "אין", "נפדין"]

def words : List String := paragraph5 ++ paragraph6
abbrev redeemable (inherentSanctity pure : Bool) := !inherentSanctity && !pure

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-manoah» then decide ((words.drop 1).take 4 = ["רב", "הונא", "בר", "מנוח"]) else
  false

theorem textualCase (items birds : Nat) :
    (inPassage «rav-huna-b-manoah» = true ∧
     (words.drop 5).take 9 = ["העופות", "והעצים", "והלבונה", "וכלי", "שרת", "שנטמאו", "אין", "להן", "פדיון"]) ∧
    (items = 4 → birds = 1 → items - birds = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Bool) :
    (inPassage «rav-huna-b-manoah» = true ∧
     (words.drop 34).take 7 = ["אלא", "לאו", "משום", "דטהורין", "בעלמא", "אין", "נפדין"]) ∧
    (redeemable false p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WoodFrankincenseAndVesselsUnredeemed
