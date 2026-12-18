import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 44b:3. Rabban Gamliel answers Proclus at 44b:1–3. Separate the alternative argument about conduct from any independent ground for prohibition. The conduct described at the drain is evidence of how visitors treat the statue. Apply the stated criterion subject to the independent bar. -/
namespace Talmud.TreatmentOfTheBathhouseStatue
open Catalog

def words : List String := ["דבר", "אחר", "אם", "נותנים", "לך", "ממון", "הרבה", "אי", "אתה", "נכנס", "לעבודת", "כוכבים", "שלך", "ערום", "ובעל", "קרי", "ומשתין", "בפניה", "זו", "עומדת", "על", "פי", "הביב", "וכל", "העם", "משתינין", "לפניה", "לא", "נאמר", "אלא", "אלהיהם", "את", "שנוהג", "בו", "משום", "אלוה", "אסור", "את", "שאינו", "נוהג", "בו", "משום", "אלוה", "מותר:"]

def context44bp1 : List String := ["מתני׳", "שאל", "פרוקלוס", "בן", "פלוספוס", "את", "ר\"ג", "בעכו", "שהיה", "רוחץ", "במרחץ", "של", "אפרודיטי", "אמר", "ליה", "כתוב", "בתורתכם", "(דברים", "יג,", "יח)", "לא", "ידבק", "בידך", "מאומה", "מן", "החרם", "מפני", "מה", "אתה", "רוחץ", "במרחץ", "של", "אפרודיטי"]
abbrev barred2116 (treatedAsGod independentBar : Bool) := treatedAsGod || independentBar
def inPassage (p : Person) : Bool :=
  if p = «proclus-b-philosophos» then decide ((context44bp1.drop 2).take 3 = ["פרוקלוס", "בן", "פלוספוס"]) else
  if p = «rabban-gamliel» then decide ((context44bp1.drop 6).take 1 = ["ר\"ג"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «proclus-b-philosophos» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 31).take 13 = ["את", "שנוהג", "בו", "משום", "אלוה", "אסור", "את", "שאינו", "נוהג", "בו", "משום", "אלוה", "מותר:"]) ∧
    (barred2116 true b ≠ barred2116 false b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (g b : Bool) :
    (inPassage «proclus-b-philosophos» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 18).take 5 = ["זו", "עומדת", "על", "פי", "הביב"] ∧
     (words.drop 37).take 7 = ["את", "שאינו", "נוהג", "בו", "משום", "אלוה", "מותר:"]) ∧
    (barred2116 g b = false ↔ g = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases b <;> decide

end Talmud.TreatmentOfTheBathhouseStatue
