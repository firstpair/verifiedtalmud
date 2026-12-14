import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 14a:3–4. Assume one company for each day. The first flag marks an elder and the second a session of judgment. A false second flag is war. -/
namespace Talmud.AngelsFromTheRiver
open Catalog

def paragraph3 : List String := ["אמר", "ליה", "שמואל", "לחייא", "בר", "רב", "בר", "אריא", "תא", "אימא", "לך", "מילתא", "מהני", "מילי", "מעליותא", "דהוה", "אמר", "אבוך", "כל", "יומא", "ויומא", "נבראין", "מלאכי", "השרת", "מנהר", "דינור", "ואמרי", "שירה", "ובטלי", "שנאמר", "(איכה", "ג,", "כג)", "חדשים", "לבקרים", "רבה", "אמונתך", "ופליגא", "דר'", "שמואל", "בר", "נחמני", "דאמר", "ר'", "שמואל", "בר", "נחמני", "אמר", "ר'", "יונתן", "כל", "דיבור", "ודיבור", "שיוצא", "מפי", "הקב\"ה", "נברא", "ממנו", "מלאך", "אחד", "שנאמר", "(תהלים", "לג,", "ו)", "בדבר", "ה'", "שמים", "נעשו", "וברוח", "פיו", "כל", "צבאם"]
def paragraph4 : List String := ["כתוב", "אחד", "אומר", "(דניאל", "ז,", "ט)", "לבושיה", "כתלג", "חיור", "ושער", "(רישיה)", "כעמר", "נקא", "וכתיב", "(שיר", "השירים", "ה,", "יא)", "קוצותיו", "תלתלים", "שחורות", "כעורב", "לא", "קשיא", "כאן", "בישיבה", "כאן", "במלחמה", "דאמר", "מר", "אין", "לך", "נאה", "בישיבה", "אלא", "זקן", "ואין", "לך", "נאה", "במלחמה", "אלא", "בחור"]

def words : List String := paragraph3 ++ paragraph4
abbrev fitting (old session : Bool) := old == session

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["שמואל"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 3).take 3 = ["לחייא", "בר", "רב"]) else
  if p = «rav» then decide ((words.drop 17).take 1 = ["אבוך"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 39).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 49).take 1 = ["יונתן"]) else
  false

theorem textualCase (c d : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 18).take 8 = ["כל", "יומא", "ויומא", "נבראין", "מלאכי", "השרת", "מנהר", "דינור"]) ∧
    (c = d * 1 → c = d) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 102).take 12 = ["אין", "לך", "נאה", "בישיבה", "אלא", "זקן", "ואין", "לך", "נאה", "במלחמה", "אלא", "בחור"]) ∧
    (fitting o s = true ↔ o = s) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

end Talmud.AngelsFromTheRiver
