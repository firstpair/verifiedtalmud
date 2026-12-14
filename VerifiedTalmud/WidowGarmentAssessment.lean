import VerifiedTalmud.Catalog
/-! 54a:16–19. The first flag selects Rav’s view, the second the widow as against the hired gleaner. Rav Ḥiyya bar Avin reports the views reversed for the gleaner. Rav Naḥman rules like Rav although the Mishnah appears to support Shmuel. -/
namespace Talmud.WidowGarmentAssessment
open Catalog

def paragraph16 : List String := ["איתמר", "אלמנה", "רב", "אמר", "שמין", "מה", "שעליה", "ושמואל", "אמר", "אין", "שמין", "מה", "שעליה", "אמר", "רב", "חייא", "בר", "אבין", "וחילופה", "בלקיט"]
def paragraph17 : List String := ["רב", "כהנא", "מתני", "וכן", "בלקיט", "ומנח", "בה", "סימנא", "יתמא", "וארמלתא", "שלח", "ופוק"]
def paragraph18 : List String := ["אמר", "רב", "נחמן", "אע\"ג", "דתנן", "במתניתין", "כוותיה", "דשמואל", "הלכתא", "כוותיה", "דרב", "דתנן", "אחד", "המקדיש", "נכסיו", "ואחד", "המעריך", "את", "עצמו", "אין", "לו", "לא", "בכסות", "אשתו", "ולא", "בכסות", "בניו", "ולא", "בצבע", "שצבע", "לשמן", "ולא", "בסנדלים", "חדשים", "שלקח", "לשמן"]
def paragraph19 : List String := ["אמר", "ליה", "רבא", "לרב", "נחמן", "וכי", "מאחר", "דתנן", "מתניתין", "כוותיה", "דשמואל", "אמאי", "הלכתא", "כוותיה", "דרב", "אמר", "ליה", "לכאורה", "כשמואל", "רהיטא", "כי", "מעיינת", "בה", "הלכתא", "כוותיה", "דרב"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev assessed (rav widow : Bool) := rav == widow

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 3 = ["רב", "אמר", "שמין"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["ושמואל"]) else
  if p = «rav-hiyya-b-avin» then decide ((words.drop 15).take 3 = ["חייא", "בר", "אבין"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 34).take 1 = ["נחמן"]) else
  if p = «rava» then decide ((words.drop 70).take 1 = ["רבא"]) else
  false

theorem textualCase (r w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 11 = ["רב", "אמר", "שמין", "מה", "שעליה", "ושמואל", "אמר", "אין", "שמין", "מה", "שעליה"] ∧
     (words.drop 18).take 2 = ["וחילופה", "בלקיט"]) ∧
    (assessed r w = true ↔ r = w) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 40).take 3 = ["הלכתא", "כוותיה", "דרב"]) ∧
    (assessed true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WidowGarmentAssessment
