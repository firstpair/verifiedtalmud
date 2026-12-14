import VerifiedTalmud.Catalog
/-! 6b:3–5. Half is burned in the morning and half in the afternoon. The theorem uses only this division; the wording of Rava’s ruling in the paragraph is difficult and is not modeled. Abba Yosei ben Yoḥanan of the next paragraph is not linked. One maneh for each of the 365 days, as taught earlier on the page, and three more for the High Priest’s handfuls. -/
namespace Talmud.IncenseHalvesAndExtraPortions
open Catalog

def paragraph3 : List String := ["מסייע", "ליה", "לרבא", "דאמר", "רבא", "שמן", "המשחה", "שפטמו", "לחצאין", "חייב", "דכתיב", "(שמות", "ל,", "לז)", "והקטרת", "אשר", "תעשה", "כל", "שתעשה", "והא", "אפשר", "דעבדה", "פרס", "בשחרית", "ופרס", "בין", "הערבים"]
def paragraph4 : List String := ["ת\"ר", "היו", "מחזירין", "אותה", "למכתשת", "פעמים", "בשנה", "בימות", "החמה", "פזורה", "שלא", "תתעפש", "בימות", "הגשמים", "צבורה", "כדי", "שלא", "תפוג", "ריחה", "וכשהוא", "שוחק", "אומר", "הדק", "היטב", "היטב", "הדק", "דברי", "אבא", "יוסי", "בן", "יוחנן"]
def paragraph5 : List String := ["ושלש", "מנין", "יתירין", "שמהן", "כ\"ג", "מכניס", "מלא", "חפניו", "ביוה\"כ", "נותן", "אותה", "למכתשת", "בערב", "יוה\"כ", "ושוחקן", "יפה", "יפה", "כדי", "שתהא", "דקה", "מן", "הדקה", "כדתניא", "(ויקרא", "טז,", "יב)", "דקה", "מה", "ת\"ל", "והלא", "כבר", "נאמר", "(שמות", "ל,", "לו)", "ושחקת", "ממנו", "הדק", "מה", "ת\"ל", "דקה", "כדי", "שתהא", "דקה", "מן", "הדקה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 5 = ["מסייע", "ליה", "לרבא", "דאמר", "רבא"]) else
  false

theorem textualCase (maneh half : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 5 = ["פרס", "בשחרית", "ופרס", "בין", "הערבים"]) ∧
    (maneh = 2 * half → maneh - half = half) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (daily : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 58).take 4 = ["ושלש", "מנין", "יתירין", "שמהן"]) ∧
    (daily = 365 → daily + 3 = 368) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.IncenseHalvesAndExtraPortions
