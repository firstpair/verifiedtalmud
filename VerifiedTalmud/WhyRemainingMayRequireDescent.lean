import VerifiedTalmud.Catalog
/-! 100a:23. Compare the two proposed limits on the analogy. On one reading Rabbi Eliezer’s reason depends on performing a mitzva. On the other Rabbi Yehoshua’s reason depends on remaining free of an ongoing transgression. In the alternative argument the blood case allowed refraining without a continuing offense. Remaining in the tree can itself prolong an offense. This distinguishes the two without deciding the earlier dilemma. -/
namespace Talmud.WhyRemainingMayRequireDescent
open Catalog

def words : List String := ["ואי", "נמי", "ע\"כ", "לא", "קאמר", "ר'", "יהושע", "התם", "שב", "ואל", "תעשה", "עדיף", "אלא"]
def context100ap19 : List String := ["א\"ר", "אליעזר", "לא", "אמרו", "אלא", "כשהוא", "בעצמו", "אמר", "לו", "ר'", "יהושע", "לא", "נאמר", "בל", "תגרע", "אלא", "כשהוא", "בעצמו"]
def context100ap21 : List String := ["לר\"א", "דאמר", "התם", "קום", "עשה", "עדיף", "ה\"נ", "ירד", "לר'", "יהושע", "דאמר", "התם", "שב", "ואל", "תעשה", "עדיף", "ה\"נ", "לא", "ירד"]
def context100ap22 : List String := ["דילמא", "לא", "היא", "ע\"כ", "לא", "קאמר", "ר\"א", "התם", "קום", "עשה", "עדיף", "אלא", "דקא", "עביד", "מצוה", "אבל", "הכא", "דלא", "עביד", "מצוה", "ה\"נ", "לא", "ירד"]
def context100bp1 : List String := ["דלא", "קא", "עביד", "איסורא", "אבל", "הכא", "דקא", "עביד", "איסורא", "הכי", "נמי", "דירד"]


def descend (favorAction fulfills ongoing : Bool) :=
  if favorAction then fulfills else ongoing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 6).take 2 = ["יהושע", "התם"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context100ap19.drop 1).take 3 = ["אליעזר", "לא", "אמרו"]) else
  false

theorem limits (f o : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (context100ap21.drop 16).take 3 = ["ה\"נ", "לא", "ירד"] ∧
     (context100ap22.drop 15).take 5 = ["אבל", "הכא", "דלא", "עביד", "מצוה"] ∧
     (words.drop 2).take 10 = ["ע\"כ", "לא", "קאמר", "ר'", "יהושע", "התם", "שב", "ואל", "תעשה", "עדיף"]) ∧
    (descend true f o ≠ descend false f o ↔ f ≠ o) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

theorem remaining (f : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (context100bp1.drop 4).take 8 = ["אבל", "הכא", "דקא", "עביד", "איסורא", "הכי", "נמי", "דירד"] ∧
     (words.drop 8).take 5 = ["שב", "ואל", "תעשה", "עדיף", "אלא"]) ∧
    (descend false f true = true ∧ descend false f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WhyRemainingMayRequireDescent
