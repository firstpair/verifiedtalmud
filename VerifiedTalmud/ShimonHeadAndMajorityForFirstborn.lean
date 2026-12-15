import VerifiedTalmud.Catalog
/-! 7a:2–3. The first flag marks firstborn status, the second Rabbi Shimon’s view. For firstborn status he requires that its head and most of its body resemble its mother. The Gemara answers that the requirement may be only for firstborn status and not for eating, so it does not apply to eating on any view. -/
namespace Talmud.ShimonHeadAndMajorityForFirstborn
open Catalog

def paragraph2 : List String := ["ת\"ש", "בהמה", "טהורה", "שילדה", "מין", "בהמה", "טמאה", "אסור", "באכילה", "ואם", "דומה", "ראשו", "ורובו", "לאמו", "חייב", "בבכורה", "שמע", "מינה", "לאכילה", "נמי", "בעי", "ר'", "שמעון", "ראשו", "ורובו"]
def paragraph3 : List String := ["לא", "לבכורה", "דוקא", "דיקא", "נמי", "דקא", "שבקה", "לאכילה", "וקם", "ליה", "אבכור", "ש\"מ", "לבכורה", "הוא", "דבעי", "ר'", "שמעון", "ראשו", "ורובו", "אבל", "לאכילה", "לא"]

def words : List String := paragraph2 ++ paragraph3
abbrev requiresHeadAndMost (forFirstborn shimonView : Bool) : Bool := forFirstborn && shimonView

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 20).take 3 = ["בעי", "ר'", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 11 = ["חייב", "בבכורה", "שמע", "מינה", "לאכילה", "נמי", "בעי", "ר'", "שמעון", "ראשו", "ורובו"]) ∧
    (requiresHeadAndMost true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 44).take 3 = ["אבל", "לאכילה", "לא"]) ∧
    (requiresHeadAndMost false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShimonHeadAndMajorityForFirstborn
