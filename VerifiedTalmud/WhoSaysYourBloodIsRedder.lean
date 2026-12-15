import VerifiedTalmud.Catalog
/-! 25b:2–4. The flags mark murder and the rape of a betrothed young woman. Rabbi (Rabbi Yehuda HaNasi, written ר' as the English reads it) derives that for either one must be killed rather than transgress; for other sins the model does not require it. The flags mark that the victim is a pursuer and that one’s own life is threatened. Rava says no one’s blood is redder: a threat to oneself never permits killing an innocent; only a pursuer may be stopped by taking his life, as the juxtaposition teaches. -/
namespace Talmud.WhoSaysYourBloodIsRedder
open Catalog

def paragraph2 : List String := ["ע\"ז", "הא", "דאמרן", "גילוי", "עריות", "ושפיכות", "דמים", "דתניא", "ר'", "אומר", "(דברים", "כב,", "כו)", "כי", "כאשר", "יקום", "איש", "על", "רעהו", "ורצחו", "נפש", "כן", "הדבר", "הזה", "וכי", "מה", "ענין", "רוצח", "אצל", "נערה", "המאורסה"]
def paragraph3 : List String := ["הרי", "זה", "בא", "ללמד", "ונמצא", "למד", "מקיש", "רוצח", "לנערה", "המאורסה", "מה", "נערה", "המאורסה", "ניתן", "להצילה", "בנפשו", "אף", "רוצח", "ניתן", "להצילו", "בנפשו", "ונערה", "המאורסה", "מרוצח", "מה", "רוצח", "יהרג", "ואל", "יעבור", "אף", "נערה", "המאורסה", "תהרג", "ואל", "תעבור"]
def paragraph4 : List String := ["ושפיכות", "דמים", "גופיה", "מנלן", "סברא", "הוא", "כי", "ההוא", "דאתא", "לקמיה", "דרבא", "א\"ל", "מרי", "דוראי", "אמר", "לי", "זיל", "קטליה", "לפלני'", "ואי", "לא", "קטלינא", "לך", "א\"ל", "ליקטלוך", "ולא", "תיקטול", "מאי", "חזית", "דדמא", "דידך", "סומק", "טפי", "דילמא", "דמא", "דההוא", "גברא", "סומק", "טפי"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev dieRatherThan (murder betrothedMaiden : Bool) : Bool := murder || betrothedMaiden
abbrev maySaveByKilling (pursuer threatToSelf : Bool) : Bool := pursuer

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 8).take 2 = ["ר'", "אומר"]) else
  if p = «rava» then decide ((words.drop 76).take 1 = ["דרבא"]) else
  false

theorem textualCase (m b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 55).take 11 = ["מה", "רוצח", "יהרג", "ואל", "יעבור", "אף", "נערה", "המאורסה", "תהרג", "ואל", "תעבור"]) ∧
    (dieRatherThan m true = true ∧ dieRatherThan true b = true ∧ dieRatherThan false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 93).take 6 = ["מאי", "חזית", "דדמא", "דידך", "סומק", "טפי"]) ∧
    (maySaveByKilling false t = false ∧ maySaveByKilling true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WhoSaysYourBloodIsRedder
