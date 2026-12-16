import VerifiedTalmud.Catalog
/-! 57a:6–7. The paired birds precede an explicit wish for fruitfulness. The text supplies the explanation immediately after the marker meaning that is. The soldiers report rebellion. The narrative introduces Bar Deroma later, after the report and the emperor’s response. -/
namespace Talmud.TheWeddingPairAndTheReportToCaesar
open Catalog

def paragraph6 : List String := ["אתרנגולא", "ואתרנגולתא", "חריב", "טור", "מלכא", "דהוו", "נהיגי", "כי", "הוו", "מפקי", "חתנא", "וכלתא", "מפקי", "קמייהו", "תרנגולא", "ותרנגולתא", "כלומר", "פרו", "ורבו", "כתרנגולים"]
def paragraph7 : List String := ["יומא", "חד", "הוה", "קא", "חליף", "גונדא", "דרומאי", "שקלינהו", "מינייהו", "נפלו", "עלייהו", "מחונהו", "אתו", "אמרו", "ליה", "לקיסר", "מרדו", "בך", "יהודאי", "אתא", "עלייהו", "הוה", "בהו", "ההוא", "בר", "דרומא", "דהוה", "קפיץ", "מילא", "וקטיל", "בהו", "שקליה", "קיסר", "לתאגיה", "ואותביה", "אארעא", "אמר", "ריבוניה", "דעלמא", "כוליה", "אי", "ניחא", "לך", "לא", "תמסריה", "לההוא", "גברא", "לדידיה", "ולמלכותיה", "בידיה", "דחד", "גברא"]

def words : List String := paragraph6 ++ paragraph7
abbrev wish154 := paragraph6.drop 17
abbrev report154 := (paragraph7.drop 16).take 3

def inPassage (p : Person) : Bool :=
  if p = «caesar1» then decide ((words.drop 35).take 1 = ["לקיסר"]) else
  if p = «bar-deroma» then decide ((words.drop 44).take 2 = ["בר", "דרומא"]) else
  false

theorem textualCase  :
    (inPassage «caesar1» = true ∧
     inPassage «bar-deroma» = true ∧
     (words.drop 14).take 6 = ["תרנגולא", "ותרנגולתא", "כלומר", "פרו", "ורבו", "כתרנגולים"]) ∧
    (wish154 = ["פרו","ורבו","כתרנגולים"] ∧ paragraph6[16]? = some "כלומר") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «caesar1» = true ∧
     inPassage «bar-deroma» = true ∧
     (words.drop 32).take 7 = ["אתו", "אמרו", "ליה", "לקיסר", "מרדו", "בך", "יהודאי"] ∧
     (words.drop 43).take 3 = ["ההוא", "בר", "דרומא"]) ∧
    (report154 = ["מרדו","בך","יהודאי"] ∧ (paragraph7.drop 23).take 3 = ["ההוא","בר","דרומא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheWeddingPairAndTheReportToCaesar
