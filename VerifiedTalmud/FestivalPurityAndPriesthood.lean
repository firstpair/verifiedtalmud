import VerifiedTalmud.Catalog
/-! 16b:9–11. Rabbi Yitzḥak requires purity on the festival. Outside it the baraita distinguishes the sons of Aaron from ordinary Israelites in the general corpse rule, setting aside exceptions. In this reading the carcass verse supplies a festival duty for everyone. The model tracks these restrictions alone. -/
namespace Talmud.FestivalPurityAndPriesthood
open Catalog

def paragraph9 : List String := ["וא\"ר", "יצחק", "חייב", "אדם", "לטהר", "את", "עצמו", "ברגל", "שנאמר", "(ויקרא", "יא,", "ח)", "ובנבלתם", "לא", "תגעו"]
def paragraph10 : List String := ["תניא", "נמי", "הכי", "ובנבלתם", "לא", "תגעו", "יכול", "יהו", "ישראל", "מוזהרין", "על", "מגע", "נבילה", "תלמוד", "לומר", "(ויקרא", "כא,", "א)", "אמור", "אל", "הכהנים", "בני", "אהרן", "בני", "אהרן", "מוזהרין", "בני", "ישראל", "אין", "מוזהרין"]
def paragraph11 : List String := ["והלא", "דברים", "קל", "וחומר", "ומה", "טומאה", "חמורה", "כהנים", "מוזהרין", "ישראלים", "אינן", "מוזהרין", "טומאה", "קלה", "לא", "כל", "שכן", "אלא", "מה", "ת\"ל", "ובנבלתם", "לא", "תגעו", "ברגל"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
inductive Contact where
  | corpse
  | animalCarcass
def restricted (priest festival : Bool) : Contact → Bool
  | .corpse => priest || festival
  | .animalCarcass => festival

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 2 = ["וא\"ר", "יצחק"]) else
  if p = «aaron» then decide ((words.drop 36).take 2 = ["בני", "אהרן"]) else
  false

theorem textualCase (priest : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 2).take 6 = ["חייב", "אדם", "לטהר", "את", "עצמו", "ברגל"] ∧
     (words.drop 38).take 7 = ["בני", "אהרן", "מוזהרין", "בני", "ישראל", "אין", "מוזהרין"]) ∧
    (restricted priest false .corpse = priest) := by
  refine ⟨by decide, ?_⟩
  cases priest <;> decide

theorem consequence (priest festival : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 57).take 5 = ["טומאה", "קלה", "לא", "כל", "שכן"] ∧
     (words.drop 62).take 7 = ["אלא", "מה", "ת\"ל", "ובנבלתם", "לא", "תגעו", "ברגל"]) ∧
    (restricted priest festival .animalCarcass = true ↔ festival = true) := by
  refine ⟨by decide, ?_⟩
  cases priest <;> cases festival <;> decide

end Talmud.FestivalPurityAndPriesthood
