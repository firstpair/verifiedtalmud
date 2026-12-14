import VerifiedTalmud.Catalog
/-! 61a:1. The first flag marks etrogim, the second other foods on the list. Etrogim alone determine fragrance. The flags are as before. Her mother had eaten etrogim while carrying her; without them the list gives no fragrance. -/
namespace Talmud.EtrogimAndFragrantChildren
open Catalog

def words : List String := ["בריי", "דאכלה", "ביעי", "הוו", "לה", "בני", "עינני", "דאכלה", "כוורי", "הוו", "לה", "בני", "חינני", "דאכלה", "כרפסא", "הוו", "לה", "בני", "זיותני", "דאכלה", "כוסברתא", "הוו", "לה", "בני", "בישרני", "דאכלה", "אתרוגא", "הוו", "לה", "בני", "ריחני", "ברתיה", "דשבור", "מלכא", "אכלה", "בה", "אמה", "אתרוגא", "והוו", "מסקי", "לה", "לקמיה", "אבוה", "בריש", "ריחני"]

abbrev fragrantChildren (ateEtrog ateOther : Bool) := ateEtrog || (ateEtrog && ateOther)

def inPassage (p : Person) : Bool :=
  if p = «king-shapur» then decide ((words.drop 31).take 3 = ["ברתיה", "דשבור", "מלכא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «king-shapur» = true ∧
     (words.drop 25).take 6 = ["דאכלה", "אתרוגא", "הוו", "לה", "בני", "ריחני"]) ∧
    (fragrantChildren true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «king-shapur» = true ∧
     (words.drop 31).take 7 = ["ברתיה", "דשבור", "מלכא", "אכלה", "בה", "אמה", "אתרוגא"]) ∧
    (fragrantChildren false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.EtrogimAndFragrantChildren
