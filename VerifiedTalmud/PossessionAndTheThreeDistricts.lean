import VerifiedTalmud.Catalog
/-! 110a:19, 110a:20, 110a:21. Against Rava’s preceding objection using the teaching of Rav Naḥman in Rabba bar Avuha’s name, test the proposed ordinary rule for orphan property. With no seizure, the presence of intermediate land alone does not establish retention. Keep the recovery of that grade of land fixed. The response allows the creditor to keep what he holds, distinguishing retention from initiating collection. Hold quality of life and other qualifications fixed. The regional and town-or-city conditions form a transitive relation. The continuation rules out the mixed-type step even inside one region. -/
namespace Talmud.PossessionAndTheThreeDistricts
open Catalog

def paragraph19 : List String := ["ולוקמה", "דאית", "להו", "ליתמי", "זיבורית", "ואית", "ליה", "לדידיה", "עידית", "ובינונית", "דאזלי", "יתמי", "גבו", "בינונית", "ומגבו", "ליה", "זיבורית", "דאי", "נמי", "בשל", "כל", "אדם", "הן", "שמין", "הא", "אין", "נפרעין", "מנכסי", "יתומים", "אלא", "מזיבורית"]
def paragraph20 : List String := ["הני", "מילי", "היכא", "דלא", "תפס", "אבל", "היכא", "דתפס", "תפס:"]
def paragraph21 : List String := ["מתני׳", "שלש", "ארצות", "לנשואין", "יהודה", "ועבר", "הירדן", "והגליל", "אין", "מוציאין", "מעיר", "לעיר", "ומכרך", "לכרך", "אבל", "באותה", "הארץ", "מוציאין", "מעיר", "לעיר", "ומכרך", "לכרך"]
def context110ap18 : List String := ["אמר", "רבא", "שתי", "תשובות", "בדבר", "חדא", "דזה", "גובה", "וזה", "גובה", "קתני", "ועוד", "לגבינהו", "ארעא", "ליתמי", "וליהדר", "וליגבינהו", "מינייהו", "כדרב", "נחמן", "דאמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "יתומים", "שגבו", "קרקע", "בחובת", "אביהן", "בעל", "חוב", "חוזר", "וגובה", "אותן", "מהן", "קשיא"]
def context110bp1 : List String := ["אבל", "לא", "מעיר", "לכרך", "ולא", "מכרך", "לעיר"]
def words : List String := paragraph19 ++ paragraph20 ++ paragraph21

inductive District where
  | judah | transjordan | galilee
  deriving DecidableEq
open District
def retainMedium (held available : Bool) := held && available
def sameClass (a b : District) (city otherCity : Bool) :=
  a = b ∧ city = otherCity

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context110ap18.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context110ap18.drop 18).take 2 = ["כדרב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((context110ap18.drop 22).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  false

theorem proposal (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 10).take 7 = ["דאזלי", "יתמי", "גבו", "בינונית", "ומגבו", "ליה", "זיבורית"] ∧
     (words.drop 25).take 6 = ["אין", "נפרעין", "מנכסי", "יתומים", "אלא", "מזיבורית"]) ∧
    (retainMedium false m = false ∧ (retainMedium true m ≠ retainMedium false m ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem seizure (h : Bool) :
    ((words.drop 31).take 9 = ["הני", "מילי", "היכא", "דלא", "תפס", "אבל", "היכא", "דתפס", "תפס:"]) ∧
    (retainMedium h true = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem regions (a b c : District) (x y z : Bool) :
    ((context110bp1.drop 0).take 7 = ["אבל", "לא", "מעיר", "לכרך", "ולא", "מכרך", "לעיר"] ∧
     (words.drop 41).take 7 = ["שלש", "ארצות", "לנשואין", "יהודה", "ועבר", "הירדן", "והגליל"] ∧
     (words.drop 54).take 8 = ["אבל", "באותה", "הארץ", "מוציאין", "מעיר", "לעיר", "ומכרך", "לכרך"]) ∧
    (sameClass a b x y → sameClass b c y z → sameClass a c x z) := by
  refine ⟨by decide, ?_⟩
  intro h k
  exact ⟨h.1.trans k.1, h.2.trans k.2⟩

end Talmud.PossessionAndTheThreeDistricts
