import VerifiedTalmud.Catalog
/-! 58a:1, 58a:2–3, 58a:6. Apply Rabbi Shimon’s two classes outside the special case of seventh-year produce. A means of later permission precludes relying on a fixed dilution ratio for this list. Assume a same-kind mixture with a nonzero trace. Apply the any-amount rule to removal, and the flavor test to eating. This does not settle the independent question of permissive growth. After the objection about crushed onions to Rabbi Ḥanina ben Antigonos’s example, consider the weeder’s case. Compare an intact persistent original with a seed that decomposes or a specimen already crushed. Other objections are left open. -/
namespace Talmud.RemovalAndEatingInTheSeventhYear
open Catalog

def paragraph1 : List String := ["כל", "דבר", "שיש", "לו", "מתירין", "כגון", "טבל", "ומעשר", "שני", "והקדש", "וחדש", "לא", "נתנו", "בהן", "חכמים", "שיעור", "וכל", "דבר", "שאין", "לו", "מתירין", "כגון", "תרומה", "ותרומת", "מעשר", "וחלה", "וערלה", "וכלאי", "הכרם", "נתנו", "בהם", "חכמים", "שיעור"]
def paragraph2 : List String := ["אמרו", "לו", "והלא", "שביעית", "אין", "לה", "מתירין", "ולא", "נתנו", "בה", "חכמים", "שיעור", "דתנן", "השביעית", "אוסרת", "כל", "שהוא", "במינה", "אמר", "להן", "אף", "אני", "לא", "אמרתי", "אלא", "לביעור"]
def paragraph3 : List String := ["אבל", "לאכילה", "בנותן", "טעם", "ודלמא", "הא", "נמי", "לחומרא", "שאני"]
def paragraph6 : List String := ["אלא", "מן", "הדא", "דתניא"]
def context57bp8 : List String := ["אלא", "מן", "הדא", "דתניא", "רבי", "שמעון", "אומר"]
def context58ap5 : List String := ["ר'", "חנניא", "בן", "אנטיגנוס", "אומר", "אם", "יכולין", "ליתלש", "בעלין", "שלהן", "אסורין", "וכנגדן", "למוצאי", "שביעית", "מותרין", "למימרא", "דגידולי", "היתר", "מעלין", "את", "האיסור", "ודלמא", "במדוכנין"]
def context58bp1 : List String := ["המנכש", "עם", "הכותי", "בחסיות", "אוכל", "מהן", "אכילת", "עראי", "ומעשרן", "ודאי"]
def context58bp2 : List String := ["רבי", "שמעון", "בן", "אלעזר", "אומר", "אם", "ישראל", "חשוד", "על", "השביעית", "למוצאי", "שביעית", "מותר", "למימרא", "דגידולי", "היתר", "מעלין", "את", "האיסור", "ודלמא", "בדבר", "שזרעו", "כלה", "הא", "תניא", "אלו", "הן", "חסיות", "כגון", "הלוף", "השום", "והבצלים"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph6

def noRatio (release seventh removal : Bool) := release || (seventh && removal)
def traceBinds (removal flavor : Bool) := removal || flavor
def distinguishes (seedPersists intact : Bool) := seedPersists && intact

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context57bp8.drop 4).take 3 = ["רבי", "שמעון", "אומר"]) else
  if p = «rabbi-hanina-b-antigonos» then decide ((context58ap5.drop 1).take 3 = ["חנניא", "בן", "אנטיגנוס"]) else
  false

theorem classes (r b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["כל", "דבר", "שיש", "לו", "מתירין"] ∧
     (words.drop 16).take 5 = ["וכל", "דבר", "שאין", "לו", "מתירין"]) ∧
    (noRatio r false b = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

theorem trace (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 46).take 5 = ["השביעית", "אוסרת", "כל", "שהוא", "במינה"] ∧
     (words.drop 59).take 4 = ["אבל", "לאכילה", "בנותן", "טעם"]) ∧
    (traceBinds true f ≠ traceBinds false f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem plant (p i : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (context58bp1.drop 0).take 4 = ["המנכש", "עם", "הכותי", "בחסיות"] ∧
     (context58bp2.drop 10).take 3 = ["למוצאי", "שביעית", "מותר"] ∧
     (context58ap5.drop 21).take 2 = ["ודלמא", "במדוכנין"] ∧
     (words.drop 68).take 4 = ["אלא", "מן", "הדא", "דתניא"]) ∧
    (distinguishes p i = false ↔ p = false ∨ i = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

end Talmud.RemovalAndEatingInTheSeventhYear
