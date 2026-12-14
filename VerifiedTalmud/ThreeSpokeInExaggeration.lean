import VerifiedTalmud.Catalog
/-! 90b:11–12. Count the Torah, the Prophets and the Sages as one each. It gives one verse for the Torah and one for the Prophets; the Sages’ example was given earlier. -/
namespace Talmud.ThreeSpokeInExaggeration
open Catalog

def paragraph11 : List String := ["אמר", "רבי", "אמי", "דברה", "תורה", "לשון", "הואי", "דברו", "נביאים", "לשון", "הואי", "דברו", "חכמים", "לשון", "הואי", "דברו", "חכמים", "לשון", "הואי", "הא", "דאמרן"]
def paragraph12 : List String := ["דברה", "תורה", "לשון", "הואי", "(דברים", "א,", "כח)", "ערים", "גדולות", "ובצורות", "בשמים", "דברו", "נביאים", "לשון", "הואי", "(מלכים", "א", "א,", "מ)", "ותבקע", "הארץ", "לקולם"]

def words : List String := paragraph11 ++ paragraph12


def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 2).take 1 = ["אמי"]) else
  false

theorem textualCase (t n s : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 3).take 12 = ["דברה", "תורה", "לשון", "הואי", "דברו", "נביאים", "לשון", "הואי", "דברו", "חכמים", "לשון", "הואי"]) ∧
    (t = 1 → n = 1 → s = 1 → t + n + s = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t n : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 28).take 4 = ["ערים", "גדולות", "ובצורות", "בשמים"] ∧
     (words.drop 40).take 3 = ["ותבקע", "הארץ", "לקולם"]) ∧
    (t = 1 → n = 1 → t + n = 2 ∧ t + n < 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeSpokeInExaggeration
