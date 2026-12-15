import VerifiedTalmud.Catalog
/-! 51b:10–11. A balcony was built so that women sat above and men below. The first flag is that women sit above; the second that men are below. Rabbi Elazar, an Amora explaining the mishna, is taken to be Rabbi Elazar ben Pedat. Women inside and men outside, then women outside and men inside, still led to levity, since neither put the women above. -/
namespace Talmud.WomenAboveMenBelow
open Catalog

def paragraph10 : List String := ["במוצאי", "יום", "טוב", "כו':", "מאי", "תיקון", "גדול", "אמר", "רבי", "אלעזר", "כאותה", "ששנינו", "חלקה", "היתה", "בראשונה", "והקיפוה", "גזוזטרא", "והתקינו", "שיהו", "נשים", "יושבות", "מלמעלה", "ואנשים", "מלמטה"]
def paragraph11 : List String := ["תנו", "רבנן", "בראשונה", "היו", "נשים", "מבפנים", "ואנשים", "מבחוץ", "והיו", "באים", "לידי", "קלות", "ראש", "התקינו", "שיהו", "נשים", "יושבות", "מבחוץ", "ואנשים", "מבפנים", "ועדיין", "היו", "באין", "לידי", "קלות", "ראש", "התקינו", "שיהו", "נשים", "יושבות", "מלמעלה", "ואנשים", "מלמטה"]

def words : List String := paragraph10 ++ paragraph11
abbrev noLevity (womenAbove menBelow : Bool) := womenAbove && menBelow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 7).take 3 = ["אמר", "רבי", "אלעזר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 17).take 7 = ["והתקינו", "שיהו", "נשים", "יושבות", "מלמעלה", "ואנשים", "מלמטה"]) ∧
    (noLevity w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 44).take 6 = ["ועדיין", "היו", "באין", "לידי", "קלות", "ראש"]) ∧
    (noLevity false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WomenAboveMenBelow
