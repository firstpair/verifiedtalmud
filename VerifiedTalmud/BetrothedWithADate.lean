import VerifiedTalmud.Catalog
/-! 12a:12–13. Statuses are 2 certain, 1 doubtful, 0 none. The first flag marks a peruta’s worth here, the second possibly in Media. Even where a kor of dates costs a dinar, Shmuel deems her betrothed, since the date may be worth a peruta in Media. Beit Hillel’s peruta is for certain betrothal; Shmuel’s date makes only a doubtful betrothal. -/
namespace Talmud.BetrothedWithADate
open Catalog

def paragraph12 : List String := ["אמר", "שמואל", "קידשה", "בתמרה", "אפילו", "עומד", "כור", "תמרים", "בדינר", "מקודשת", "חיישינן", "שמא", "שוה", "פרוטה", "במדי"]
def paragraph13 : List String := ["והא", "אנן", "תנן", "ב\"ה", "אומרים", "בפרוטה", "ובשוה", "פרוטה", "לא", "קשיא", "הא", "בקידושי", "ודאי", "הא", "בקידושי", "ספק"]

def words : List String := paragraph12 ++ paragraph13
abbrev betrothal (worthPerutaHere worthElsewhere : Bool) : Nat := if worthPerutaHere then 2 else if worthElsewhere then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 8 = ["קידשה", "בתמרה", "אפילו", "עומד", "כור", "תמרים", "בדינר", "מקודשת"]) ∧
    (betrothal false true = 1 ∧ betrothal false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 25).take 6 = ["הא", "בקידושי", "ודאי", "הא", "בקידושי", "ספק"]) ∧
    (betrothal true m = 2) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BetrothedWithADate
