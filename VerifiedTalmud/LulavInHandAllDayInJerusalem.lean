import VerifiedTalmud.Catalog
/-! 41b:12–14. The first flag says the act needs free hands (reading the Torah, the priestly blessing), the second that he has sent the lulav home with his son, slave or agent on entering the study hall. Otherwise the lulav stayed in his hand: walking, praying, visiting the sick. Rabbi Elazar bar Tzadok is left unnamed because the catalog has two identical entries for him; Rabbi Yosei of the next mishna clause is the Tanna Rabbi Yosei ben Ḥalafta, and Abaye begins the next discussion. How vigilant they were in mitzvot: whenever the hands were free and the lulav had not been sent home, it was held, so the only remaining question is whether it was sent home. -/
namespace Talmud.LulavInHandAllDayInJerusalem
open Catalog

def paragraph12 : List String := ["תניא", "רבי", "אלעזר", "בר", "צדוק", "אומר", "כך", "היה", "מנהגן", "של", "אנשי", "ירושלים", "אדם", "יוצא", "מביתו", "ולולבו", "בידו", "הולך", "לבית", "הכנסת", "לולבו", "בידו", "קורא", "קריאת", "שמע", "ומתפלל", "ולולבו", "בידו", "קורא", "בתורה", "ונושא", "את", "כפיו", "מניחו", "על", "גבי", "קרקע", "הולך", "לבקר", "חולים", "ולנחם", "אבלים", "לולבו", "בידו", "נכנס", "לבית", "המדרש", "משגר", "לולבו", "ביד", "בנו", "וביד", "עבדו", "וביד", "שלוחו"]
def paragraph13 : List String := ["מאי", "קמ\"ל", "להודיעך", "כמה", "היו", "זריזין", "במצות:"]
def paragraph14 : List String := ["רבי", "יוסי", "אומר", "י\"ט:", "אמר", "אביי"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev lulavInHand (needsHands sentHome : Bool) : Bool := !needsHands && !sentHome

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 62).take 3 = ["רבי", "יוסי", "אומר"]) else
  if p = «abaye» then decide ((words.drop 66).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 28).take 9 = ["קורא", "בתורה", "ונושא", "את", "כפיו", "מניחו", "על", "גבי", "קרקע"]) ∧
    (lulavInHand true s = false ∧ lulavInHand false false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 57).take 4 = ["להודיעך", "כמה", "היו", "זריזין"]) ∧
    (lulavInHand false s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LulavInHandAllDayInJerusalem
