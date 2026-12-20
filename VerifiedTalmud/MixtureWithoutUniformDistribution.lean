import VerifiedTalmud.Catalog
/-! 80b:7–8, 80b:9, 80b:10, 80b:11, 80b:12. In the case discussed after Rabbi Eliezer’s ruling, the lower component drawn cannot exceed the entire lower supply. Drawing more than that supply necessarily takes some upper blood. In the Sages’ interpretation a representative draw includes both components. Without that assumption a positive draw within either supply can be entirely one component. This concerns the outcome, distinct from agreement of the parties. For two one-unit supplies model applying the entire mixture in the one placement. Conservation forces both units to be present. Count the total assigned over the series of placements. Exhausting both supplies fixes their aggregate contributions, without saying how they are distributed among placements. With only one whole unit of the latter blood, exhausting five units can never yield a second full unit from that source. This is the difficulty raised by Rabbi Yehoshua’s objection about adding. -/
namespace Talmud.MixtureWithoutUniformDistribution
open Catalog

def paragraph7 : List String := ["ת\"ש", "נתנן", "למעלה", "ולא", "נמלך", "[אלו", "ואלו", "מודים", "שיחזור]", "ויתן", "למטה", "ואלו", "ואלו", "עלו", "לו"]
def paragraph8 : List String := ["הכא", "נמי", "ברובא", "עליונים", "וקא", "יהיב", "למעלה", "שיעור", "תחתונים", "ועוד"]
def paragraph9 : List String := ["[והא", "אלו", "ואלו", "עלו", "לו", "קתני]", "מי", "קתני", "אלו", "ואלו", "מודים", "אלו", "ואלו", "עלו", "לו", "קתני", "סיפא", "אתאן", "לרבנן", "דאמרי", "יש", "בילה"]
def paragraph10 : List String := ["תא", "שמע", "הניתנין", "במתנה", "אחת", "שנתערבו", "בניתנין", "במתנה", "אחת", "ינתנו", "במתנה", "אחת", "ואי", "אמרת", "אין", "בילה", "אמאי", "ינתנו", "במתנה", "אחת", "דילמא", "מהאי", "קיהיב", "ומהאי", "לא", "קיהיב", "כגון", "שנתערבו", "אחת", "באחת"]
def paragraph11 : List String := ["מתן", "ארבע", "במתן", "ארבע", "הכא", "נמי", "שנתערבו", "ארבע", "בארבע"]
def paragraph12 : List String := ["מתן", "ארבע", "במתנה", "אחת"]
def context80bp5 : List String := ["ת\"ש", "נתן", "למטה", "ולא", "נמלך", "ר\"א", "אומר", "יחזור", "ויתן", "למעלה", "והתחתונים", "עלו", "לו"]
def context81ap1 : List String := ["וכי", "תימא", "ה\"נ", "בנתערב", "באחת", "אי", "הכי", "אמר", "לו", "רבי", "יהושע", "הרי", "הוא", "עובר", "על", "בל", "תוסיף", "הכא", "בל", "תוסיף", "מהיכא"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12

def combinedAmount (x y : Nat) := x + y

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context80bp5.drop 5).take 1 = ["ר\"א"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context81ap1.drop 9).take 2 = ["רבי", "יהושע"]) else
  false

theorem forcingSomeUpperBlood (lowerDraw lowerSupply upperDraw : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 6 = ["ויתן", "למטה", "ואלו", "ואלו", "עלו", "לו"] ∧
     (words.drop 22).take 3 = ["שיעור", "תחתונים", "ועוד"]) ∧
    (lowerDraw ≤ lowerSupply → lowerSupply < combinedAmount upperDraw lowerDraw → 0 < upperDraw) := by
  refine ⟨by decide, ?_⟩
  unfold combinedAmount
  omega

theorem countsForBoth (draw a b : Nat) :
    ((words.drop 31).take 5 = ["מי", "קתני", "אלו", "ואלו", "מודים"] ∧
     (words.drop 44).take 3 = ["דאמרי", "יש", "בילה"]) ∧
    (0 < draw → draw ≤ a → ∃ x y, combinedAmount x y = draw ∧ x ≤ a ∧ y ≤ b ∧ y = 0) := by
  refine ⟨by decide, ?_⟩
  intro _ h
  exact ⟨draw,0, by simp [combinedAmount],h,Nat.zero_le _,rfl⟩

theorem singleWithSingle (x y : Nat) :
    ((words.drop 67).take 6 = ["דילמא", "מהאי", "קיהיב", "ומהאי", "לא", "קיהיב"] ∧
     (words.drop 74).take 3 = ["שנתערבו", "אחת", "באחת"]) ∧
    (x ≤ 1 → y ≤ 1 → combinedAmount x y = 2 → x = 1 ∧ y = 1) := by
  refine ⟨by decide, ?_⟩
  unfold combinedAmount
  omega

theorem fourWithFour (x y : Nat) :
    ((words.drop 81).take 5 = ["הכא", "נמי", "שנתערבו", "ארבע", "בארבע"]) ∧
    (x ≤ 4 → y ≤ 4 → combinedAmount x y = 8 → x = 4 ∧ y = 4) := by
  refine ⟨by decide, ?_⟩
  unfold combinedAmount
  omega

theorem fourWithOne (x y : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (context81ap1.drop 11).take 6 = ["הרי", "הוא", "עובר", "על", "בל", "תוסיף"] ∧
     (words.drop 86).take 4 = ["מתן", "ארבע", "במתנה", "אחת"]) ∧
    (x ≤ 4 → y ≤ 1 → combinedAmount x y = 5 → x = 4 ∧ y < 2) := by
  refine ⟨by decide, ?_⟩
  unfold combinedAmount
  omega

end Talmud.MixtureWithoutUniformDistribution
