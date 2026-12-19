import VerifiedTalmud.Catalog
/-! 2b:10–11. For a sin offering let benefit denote any positive benefit meeting the cited test. The living case also needs damage. Distinguish this comparison from the question of Torah or rabbinic force. A narrower rabbinic rule could cover a familiar atoning offering alone. Ulla in Rabbi Yoḥanan’s name includes the other dead offerings even if people would normally avoid them. Compare at positive benefit. -/
namespace Talmud.MisuseOfDeadOfferings
open Catalog

def paragraph10 : List String := ["מתו", "נמי", "תנינא", "הנהנה", "מן", "החטאת", "כשהיא", "חיה", "לא", "מעל", "עד", "שיפגום", "וכשהיא", "מתה", "כיון", "דנהנה", "כל", "שהוא", "מעל"]
def paragraph11 : List String := ["סלקא", "דעתך"]

def words : List String := paragraph10 ++ paragraph11
def context2bp7 : List String := ["ומי", "איכא", "מעילה", "מדרבנן", "אין", "דאמר", "עולא", "א\"ר", "יוחנן", "קדשים", "שמתו", "יצאו", "מידי", "מעילה", "דבר", "תורה", "אלמא", "מדאורייתא", "לא", "אית", "להון", "בדרבנן", "אית", "בהון", "ה\"נ", "מדרבנן"]
def context3ap1 : List String := ["אמינא", "חטאת", "הואיל", "ולכפרה", "קא", "אתיא", "לא", "בדילין", "מינה", "אבל", "קדשים", "הואיל", "ולאו", "לכפרה", "קאתי", "בדילי", "מנהון", "ולית", "בהו", "מעילה", "קמ\"ל"]
def sinCase (alive benefit damaged : Bool) := benefit && (!alive || damaged)
def afterDeath (general sinOffering benefit : Bool) := benefit && (general || sinOffering)
def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context2bp7.drop 6).take 1 = ["עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context2bp7.drop 7).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (b d : Bool) :
    ((words.drop 6).take 13 = ["כשהיא", "חיה", "לא", "מעל", "עד", "שיפגום", "וכשהיא", "מתה", "כיון", "דנהנה", "כל", "שהוא", "מעל"]) ∧
    (sinCase true b d ≠ sinCase false b d ↔ b = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 2 = ["סלקא", "דעתך"]) ∧
    (((context3ap1.drop 1).take 8 = ["חטאת", "הואיל", "ולכפרה", "קא", "אתיא", "לא", "בדילין", "מינה"] ∧ (context3ap1.drop 15).take 6 = ["בדילי", "מנהון", "ולית", "בהו", "מעילה", "קמ\"ל"]) ∧ (afterDeath true s true ≠ afterDeath false s true ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MisuseOfDeadOfferings
