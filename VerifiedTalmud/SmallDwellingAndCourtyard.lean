import VerifiedTalmud.Catalog
/-! 3b:1, 3b:5–7, 3b:8, 3b:12, 3b:13. Read the earlier four-by-four minimum dimensionally for the building considered here. Arbitrary length still leaves it below the dwelling threshold. Represent the small building as a courtyard but not a dwelling. Only the joining of alleyways accepts that lesser location. Apply fitness for the intended purpose. A usable watch hut can pass while the unusable building fails. Both the count of eligible doorways under Rav Huna and their fixed four-cubit allocations under Rav Ḥisda have zero contribution from this structure. Even stated abandonment is disregarded here. With no recognized floor change the original height remains over twenty cubits. -/
namespace Talmud.SmallDwellingAndCourtyard
open Catalog

def paragraph1 : List String := ["ואין", "עושין", "אותו", "עיבור", "בין", "שתי", "עיירות", "ואין", "האחין", "והשותפין", "חולקין", "בו"]
def paragraph5 : List String := ["מ\"ט", "דלא", "גרע", "מחצר", "שבמבוי", "דתנן", "עירובי", "חצירות", "בחצר", "שיתופי", "מבוי", "במבוי"]
def paragraph6 : List String := ["והוינן", "בה", "עירובי", "חצירות", "בחצר", "והתנן", "הנותן", "עירובו", "בבית", "שער", "אכסדרה", "ומרפסת", "אינו", "עירוב", "והדר", "שם", "אינו", "אוסר"]
def paragraph7 : List String := ["אלא", "אימא", "עירובי", "חצירות", "בבית", "שבחצר", "ושיתופי", "מבואות", "בחצר", "שבמבוי", "והאי", "לא", "גרע", "מחצר", "שבמבוי"]
def paragraph8 : List String := ["ואין", "עושין", "אותו", "עיבור", "בין", "שתי", "עיירות", "דאפי'", "כבורגנין", "לא", "משוינן", "ליה", "מ\"ט", "בורגנין", "חזו", "למילתייהו", "והאי", "לא", "חזי", "למילתיה"]
def paragraph12 : List String := ["דהני", "מילי", "בית", "דלמהוי", "קאי", "יהבינא", "ליה", "חצר", "האי", "דלמיסתר", "קאי", "לא", "יהבינן", "ליה", "חצר:"]
def paragraph13 : List String := ["היתה", "גבוהה", "מעשרים", "אמה", "ובא", "למעטה", "בכרים", "וכסתות", "לא", "הוי", "מיעוט"]

def words : List String := paragraph1 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph12 ++ paragraph13
def context3ap13 : List String := ["מאן", "תנא", "להא", "דתנו", "רבנן", "בית", "שאין", "בו", "ארבע", "אמות", "על", "ארבע", "אמות", "פטור", "מן", "המזוזה", "ומן", "המעקה", "ואינו", "מטמא", "בנגעים", "ואינו", "נחלט", "בבתי", "ערי", "חומה"]
def context3ap14 : List String := ["ואין", "חוזרין", "עליו", "מעורכי", "המלחמה", "ואין", "מערבין", "בו", "ואין", "משתתפין", "בו", "ואין", "מניחין", "בו", "עירוב"]
def context3bp11 : List String := ["אלא", "אימא", "אין", "בו", "דין", "חלוקה", "כחצר", "דאמר", "רב", "הונא", "חצר", "לפי", "פתחיה", "מתחלקת", "ורב", "חסדא", "אמר", "נותן", "לכל", "פתח", "ופתח", "ארבע", "אמות", "והשאר", "חולקין", "אותו", "בשוה"]
def context4ap1 : List String := ["ואע\"ג", "דבטלינהו", "[לכולהו]", "משום", "דבטלה", "דעתו", "אצל", "כל", "אדם"]
def dwelling (width length : Nat) := decide (4 ≤ width ∧ 4 ≤ length)
def storage (house courtyard : Bool) := (house,house || courtyard)
def extension (suitable : Bool) (_temporary : Bool) := suitable
def frontage (stays : Bool) (doors : Nat) := if stays then 4 * doors else 0
def reduced (height amount : Nat) (counts : Bool) := height - if counts then amount else 0
def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context3bp11.drop 7).take 3 = ["דאמר", "רב", "הונא"]) else
  if p = «rav-chisda» then decide ((context3bp11.drop 14).take 3 = ["ורב", "חסדא", "אמר"]) else
  false

theorem dimensions (w l : Nat) :
    ((words.drop 0).take 4 = ["ואין", "עושין", "אותו", "עיבור"]) ∧
    (((context3ap13.drop 5).take 8 = ["בית", "שאין", "בו", "ארבע", "אמות", "על", "ארבע", "אמות"] ∧ (context3ap14.drop 11).take 4 = ["ואין", "מניחין", "בו", "עירוב"]) ∧ (w < 4 → dwelling w l = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [dwelling] <;> omega

theorem twoDeposits  :
    ((words.drop 13).take 4 = ["דלא", "גרע", "מחצר", "שבמבוי"] ∧
     (words.drop 36).take 2 = ["אינו", "עירוב"] ∧
     (words.drop 44).take 4 = ["עירובי", "חצירות", "בבית", "שבחצר"]) ∧
    (storage false true = (false,true) ∧ storage true false = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem hut  :
    ((words.drop 70).take 3 = ["בורגנין", "חזו", "למילתייהו"]) ∧
    (extension true true ≠ extension false false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem doorways (doors : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 85).take 3 = ["האי", "דלמיסתר", "קאי"]) ∧
    (frontage false doors = 0 ∧ frontage true doors = 4 * doors) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,rfl⟩

theorem cushions (h n : Nat) :
    ((words.drop 97).take 3 = ["למעטה", "בכרים", "וכסתות"]) ∧
    (((context4ap1.drop 3).take 6 = ["משום", "דבטלה", "דעתו", "אצל", "כל", "אדם"]) ∧ (20 < h → 20 < reduced h n false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [reduced]

end Talmud.SmallDwellingAndCourtyard
