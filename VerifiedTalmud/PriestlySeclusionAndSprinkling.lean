import VerifiedTalmud.Catalog
/-! 8a:15. Sanctity for the High Priest allows contact with fellow priests. The purity precaution for the priest burning the heifer bars that contact. This is the contrast completed on the next side. Count sprinkling on all seven days or only days three and seven. Rabbi Meir and Rabbi Yosei each give the same schedule to both priests. Rabbi Ḥanina the deputy supplies a second difference. -/
namespace Talmud.PriestlySeclusionAndSprinkling
open Catalog

def words : List String := ["כמאן", "אזלא", "הא", "דתנו", "רבנן", "אין", "בין", "כהן", "השורף", "את", "הפרה", "לכהן", "גדול", "ביום", "הכפורים", "אלא"]

def context8ap6 : List String := ["נימא", "הני", "תנאי", "כהני", "תנאי", "דתניא", "אחד", "זה", "ואחד", "זה", "מזין", "עליו", "כל", "שבעה", "מכל", "חטאות", "שהיו", "שם", "דברי", "רבי", "מאיר", "רבי", "יוסי", "אומר", "אין", "מזין", "עליו", "אלא", "שלישי", "ושביעי", "בלבד", "ר'", "חנינא", "סגן", "הכהנים", "אומר", "כהן", "השורף", "את", "הפרה", "מזין", "עליו", "כל", "שבעה", "כה\"ג", "ביוה\"כ", "אין", "מזין", "עליו", "אלא", "שלישי", "ושביעי"]
def context8bp1 : List String := ["שזה", "פרישתו", "לקדושה", "ואחיו", "הכהנים", "נוגעין", "בו", "וזה", "פרישתו", "לטהרה", "ואין", "אחיו", "הכהנים", "נוגעין", "בו", "כמאן", "או", "ר\"מ", "או", "רבי", "יוסי", "דאי", "ר'", "חנינא", "סגן", "הכהנים", "הא", "איכא", "נמי", "הא"]
inductive Teacher where
  | meir | yose | deputy
  deriving DecidableEq
def sprays (t : Teacher) (heifer : Bool) : Nat :=
  match t with
  | .meir => 7
  | .yose => 2
  | .deputy => if heifer then 7 else 2
def touching (heifer : Bool) := !heifer
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context8ap6.drop 19).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context8ap6.drop 21).take 2 = ["רבי", "יוסי"]) else
  if p = «rabbi-hanina-segan-hakohanim» then decide ((context8ap6.drop 31).take 4 = ["ר'", "חנינא", "סגן", "הכהנים"]) else
  false

theorem textualCase  :
    ((words.drop 5).take 11 = ["אין", "בין", "כהן", "השורף", "את", "הפרה", "לכהן", "גדול", "ביום", "הכפורים", "אלא"]) ∧
    (((context8bp1.drop 2).take 5 = ["לקדושה", "ואחיו", "הכהנים", "נוגעין", "בו"] ∧ (context8bp1.drop 9).take 6 = ["לטהרה", "ואין", "אחיו", "הכהנים", "נוגעין", "בו"]) ∧ (touching false = true ∧ touching true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Teacher) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 0).take 5 = ["כמאן", "אזלא", "הא", "דתנו", "רבנן"]) ∧
    (((context8bp1.drop 16).take 5 = ["או", "ר\"מ", "או", "רבי", "יוסי"]) ∧ (sprays t true = sprays t false ↔ t ≠ .deputy)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.PriestlySeclusionAndSprinkling
