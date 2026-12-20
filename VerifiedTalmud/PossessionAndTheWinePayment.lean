import VerifiedTalmud.Catalog
/-! 5:9:1. In the dispatch setting mentioned by Bar Kappara, number instants from zero and test possession at the time of the request. A substituted payment is available strictly before possession. Fix the moment of acquisition, assuming no later reversal of ownership. The ban persists through all delays. -/
namespace Talmud.PossessionAndTheWinePayment
open Catalog

def words : List String := ["משנה:", "אוּמָּנִים", "יִשְׂרָאֵל", "שֶׁשָּׁלַח", "לָהֶם", "נָכְרִי", "חָבִית", "שֶׁל", "יֵין", "נֶסֶךְ", "מוּתָּר", "שֶׁיֹּאמְרוּ", "לוֹ", "תֶּן", "לָנוּ", "אֶת", "דָּמֶיהָ.", "אִם", "מִשֶּׁנִּכְנָס", "לִרְשׁוּתָן", "אָסוּר."]
def context5s9p2 : List String := ["הלכה:", "אוּמָּנִין", "יִשְׂרָאֵל", "כול׳.", "וְאֵין", "אָסוּר", "מִשּׁוּם", "יַיִן", "נֶסֶךְ.", "תַּנֵּי", "בַר", "קַפָּרָא.", "בִּמְשַׁלֵּחַ", "בַּבָּתִּים."]


def canAsk (requested acquired : Nat) := requested < acquired

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((context5s9p2.drop 9).take 3 = ["תַּנֵּי", "בַר", "קַפָּרָא."]) else
  false

theorem acquisitionBoundary (a t : Nat) :
    (inPassage «bar-kappara» = true ∧
     (context5s9p2.drop 12).take 2 = ["בִּמְשַׁלֵּחַ", "בַּבָּתִּים."] ∧
     (words.drop 10).take 7 = ["מוּתָּר", "שֶׁיֹּאמְרוּ", "לוֹ", "תֶּן", "לָנוּ", "אֶת", "דָּמֶיהָ."] ∧
     (words.drop 17).take 4 = ["אִם", "מִשֶּׁנִּכְנָס", "לִרְשׁוּתָן", "אָסוּר."]) ∧
    (0 < a → (canAsk t a ∧ ¬ canAsk (t+1) a ↔ t+1 = a)) := by
  refine ⟨by decide, ?_⟩
  unfold canAsk
  omega

theorem delay (t a d : Nat) :
    ((words.drop 17).take 4 = ["אִם", "מִשֶּׁנִּכְנָס", "לִרְשׁוּתָן", "אָסוּר."]) ∧
    (¬ canAsk t a → ¬ canAsk (t+d) a) := by
  refine ⟨by decide, ?_⟩
  unfold canAsk
  omega

end Talmud.PossessionAndTheWinePayment
