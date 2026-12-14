import VerifiedTalmud.Catalog
/-! 79b:2–3. The first flag is false for fruit; the second records a fixed meal. The first flag is true for bread. -/
namespace Talmud.FruitOutsideTheSukkah
open Catalog

def paragraph2 : List String := ["רבא", "אמר", "התם", "היינו", "טעמא", "משום", "דהוו", "ליה", "פירי", "ופירי", "לא", "בעו", "סוכה", "מיתיבי", "אמר", "רבי", "כשהיינו", "לומדים", "תורה", "אצל", "רבי", "אלעזר", "בן", "שמוע", "הביאו", "לפנינו", "תאנים", "וענבים", "ואכלנום", "אכילת", "עראי", "חוץ", "לסוכה", "אכילת", "עראי", "אין", "אכילת", "קבע", "לא", "אימא", "אכלנום", "כאכילת", "עראי", "חוץ", "לסוכה"]
def paragraph3 : List String := ["איבע\"א", "אכלנום", "אכילת", "קבע", "ואכלנו", "פת", "אכילת", "עראי", "בהדייהו", "חוץ", "לסוכה"]

def words : List String := paragraph2 ++ paragraph3
abbrev outsideAllowed (bread fixedMeal : Bool) := !(bread && fixedMeal)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rabi» then decide ((words.drop 14).take 3 = ["אמר", "רבי", "כשהיינו"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 20).take 4 = ["רבי", "אלעזר", "בן", "שמוע"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 6).take 7 = ["דהוו", "ליה", "פירי", "ופירי", "לא", "בעו", "סוכה"]) ∧
    (outsideAllowed false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 46).take 7 = ["אכלנום", "אכילת", "קבע", "ואכלנו", "פת", "אכילת", "עראי"]) ∧
    (outsideAllowed true f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FruitOutsideTheSukkah
