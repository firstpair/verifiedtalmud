import VerifiedTalmud.Catalog
/-! 15b:11–12. The mishna lists five kinds. The flags mark that each item is called teruma in the Torah. All of them are called teruma, as challa is in “you shall set apart challa as teruma”, so any two combine. -/
namespace Talmud.FiveTerumotCombine
open Catalog

def paragraph11 : List String := ["מתני׳", "התרומה", "ותרומת", "מעשר", "ותרומת", "מעשר", "של", "דמאי", "והחלה", "והביכורים", "מצטרפין", "זה", "עם", "זה", "לאסור", "ולחייב", "עליהן", "את", "החומש", "כל", "הפיגולים", "מצטרפין", "זה", "עם", "זה", "וכל", "הנותרים", "מצטרפין", "זה", "עם", "זה:"]
def paragraph12 : List String := ["גמ׳", "מאי", "טעמא", "כולהו", "איקרו", "תרומה", "גבי", "חלה", "כתיב", "(במדבר", "טו,", "כ)", "ראשית", "עריסותיכם", "חלה", "תרימו", "תרומה"]

def words : List String := paragraph11 ++ paragraph12
abbrev terumaKinds : List String := ["teruma", "teruma of the tithe", "teruma of the tithe of demai", "challa", "first fruits"]
abbrev combine (firstCalledTeruma secondCalledTeruma : Bool) : Bool := firstCalledTeruma && secondCalledTeruma

theorem textualCase  :
    ((words.drop 1).take 9 = ["התרומה", "ותרומת", "מעשר", "ותרומת", "מעשר", "של", "דמאי", "והחלה", "והביכורים"]) ∧
    (terumaKinds.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 43).take 5 = ["ראשית", "עריסותיכם", "חלה", "תרימו", "תרומה"]) ∧
    (combine true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FiveTerumotCombine
