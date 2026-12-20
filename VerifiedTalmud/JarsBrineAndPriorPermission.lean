import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 33a:14, 33a:15. Compare wine with brine or fish sauce. Ordinary wine requires the suitable new scraped jar in this contrast. The other use is also described for old jars. The continuation supplies both question and evidence. Rav Zevid bar Oshaya’s teaching expressly permits the prospective use of old jars for brine. -/
namespace Talmud.JarsBrineAndPriorPermission
open Catalog

def paragraph14 : List String := ["ת\"ר", "קנקנים", "של", "עובדי", "כוכבים", "חדשים", "גרודים", "מותרין", "ישנים", "ומזופפין", "אסורין", "עובד", "כוכבים", "נותן", "לתוכן", "יין", "ישראל", "נותן", "לתוכן", "מים", "עובד", "כוכבים", "נותן", "לתוכן", "יין", "ישראל", "נותן", "לתוכן", "ציר", "ומורייס", "ואינו", "חושש"]
def paragraph15 : List String := ["איבעיא", "להו"]
def context33bp1 : List String := ["לכתחלה", "או", "דיעבד", "ת\"ש", "דתני", "רב", "זביד", "בר", "אושעיא", "הלוקח", "קנקנים", "מן", "העובדי", "כוכבים", "חדשים", "נותן", "לתוכן", "יין", "ישנים", "נותן", "לתוכן", "ציר", "ומורייס", "לכתחלה"]
def words : List String := paragraph14 ++ paragraph15

def useJar (newScraped brine : Bool) := newScraped || brine

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid-b-oshaya» then decide ((context33bp1.drop 5).take 4 = ["רב", "זביד", "בר", "אושעיא"]) else
  false

theorem contents (newJar : Bool) :
    ((words.drop 5).take 6 = ["חדשים", "גרודים", "מותרין", "ישנים", "ומזופפין", "אסורין"] ∧
     (words.drop 25).take 5 = ["ישראל", "נותן", "לתוכן", "ציר", "ומורייס"]) ∧
    (useJar newJar false = newJar ∧ useJar newJar true = true) := by
  refine ⟨by decide, ?_⟩
  cases newJar <;> decide

theorem timing :
    (inPassage «rav-zevid-b-oshaya» = true ∧
     (context33bp1.drop 18).take 6 = ["ישנים", "נותן", "לתוכן", "ציר", "ומורייס", "לכתחלה"] ∧
     (words.drop 32).take 2 = ["איבעיא", "להו"]) ∧
    (useJar false true = true ∧ useJar false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JarsBrineAndPriorPermission
