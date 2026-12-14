import VerifiedTalmud.Catalog
/-! 71a:11–12. Code the name written with yod and heh as 1 and the name read with alef and dalet as 2. The first flag marks the early period; the second a discreet priest. Rabbi Tarfon then testifies that the High Priest concealed the name in the melody of the other priests. -/
namespace Talmud.WrittenOneWayReadAnother
open Catalog

def paragraph11 : List String := ["רבי", "אבינא", "רמי", "כתיב", "(שמות", "ג,", "טו)", "זה", "שמי", "וכתיב", "(שמות", "ג,", "טו)", "זה", "זכרי", "אמר", "הקב\"ה", "לא", "כשאני", "נכתב", "אני", "נקרא", "נכתב", "אני", "ביו\"ד", "ה\"י", "ונקרא", "באל\"ף", "דל\"ת"]
def paragraph12 : List String := ["ת\"ר", "בראשונה", "שם", "בן", "שתים", "עשרה", "אותיות", "היו", "מוסרין", "אותו", "לכל", "אדם", "משרבו", "הפריצים", "היו", "מוסרים", "אותו", "לצנועים", "שבכהונה", "והצנועים", "שבכהונה", "מבליעים", "אותו", "בנעימת", "אחיהם", "הכהנים", "תניא", "אמר", "רבי", "טרפון", "פעם", "אחת", "עליתי", "אחר", "אחי", "אמי", "לדוכן", "והטיתי", "אזני", "אצל", "כהן", "גדול", "ושמעתי", "שהבליע", "שם", "בנעימת", "אחיו", "הכהנים"]

def words : List String := paragraph11 ++ paragraph12
abbrev readAs (written : Nat) : Nat := if written = 1 then 2 else written
abbrev receives (early discreetPriest : Bool) : Bool := early || discreetPriest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avina» then decide ((words.drop 1).take 1 = ["אבינא"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 58).take 1 = ["טרפון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-avina» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 7).take 3 = ["זה", "שמי", "וכתיב"] ∧
     (words.drop 13).take 2 = ["זה", "זכרי"] ∧
     (words.drop 17).take 5 = ["לא", "כשאני", "נכתב", "אני", "נקרא"]) ∧
    (readAs 1 = 2 ∧ readAs 1 ≠ 1 ∧ readAs 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-avina» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 30).take 18 = ["בראשונה", "שם", "בן", "שתים", "עשרה", "אותיות", "היו", "מוסרין", "אותו", "לכל", "אדם", "משרבו", "הפריצים", "היו", "מוסרים", "אותו", "לצנועים", "שבכהונה"]) ∧
    (receives true d = true ∧ receives false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WrittenOneWayReadAnother
