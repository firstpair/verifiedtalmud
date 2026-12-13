import VerifiedTalmud.Catalog
/-! 1:6:1. In Rabbi Ḥananya’s example represent more severe impurity by a lower positive rank. Taking the more severe rank changes the first rank precisely when the other is lower. The reported instance compares two already impure pieces. In the rank model, combining positive ranks can never produce the zero marker reserved here for an unclassified piece. -/
namespace Talmud.DeputyPriestBurningTogether
open Catalog

def words : List String := ["משנה:", "רִבִּי", "חֲנַנְיָה", "סְגַן", "הַכֹּהֲנִים", "אוֹמֵר", "מִימֵיהֶן", "שֶׁל", "כֹּהֲנִים", "לֹא", "נִמְנְעוּ", "מִלִּשְׂרוֹף", "אֶת", "הַבָּשָׂר", "שֶׁנִּיטְמָא", "בִוְולַד", "הַטּוּמְאָה", "עִם", "בָּשָׂר", "שֶׁנִּיטְמָא", "בְאַב", "הַטּוּמְאָה", "אַף", "עַל", "פִּי", "שֶׁמּוֹסִיפִין", "לוֹ", "טוּמְאָה", "עַל", "טוּמְאָתוֹ:"]

def afterContact (first second : Nat) := min first second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-segan-hakohanim» then decide ((words.drop 1).take 4 = ["רִבִּי", "חֲנַנְיָה", "סְגַן", "הַכֹּהֲנִים"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 11).take 11 = ["מִלִּשְׂרוֹף", "אֶת", "הַבָּשָׂר", "שֶׁנִּיטְמָא", "בִוְולַד", "הַטּוּמְאָה", "עִם", "בָּשָׂר", "שֶׁנִּיטְמָא", "בְאַב", "הַטּוּמְאָה"] ∧
     (words.drop 22).take 8 = ["אַף", "עַל", "פִּי", "שֶׁמּוֹסִיפִין", "לוֹ", "טוּמְאָה", "עַל", "טוּמְאָתוֹ:"]) ∧
    (afterContact a b < a ↔ b < a) := by
  refine ⟨by decide, ?_⟩
  simp [afterContact] <;> omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 6).take 6 = ["מִימֵיהֶן", "שֶׁל", "כֹּהֲנִים", "לֹא", "נִמְנְעוּ", "מִלִּשְׂרוֹף"] ∧
     (words.drop 25).take 5 = ["שֶׁמּוֹסִיפִין", "לוֹ", "טוּמְאָה", "עַל", "טוּמְאָתוֹ:"]) ∧
    (0 < a → 0 < b → 0 < afterContact a b) := by
  refine ⟨by decide, ?_⟩
  simp [afterContact] <;> omega

end Talmud.DeputyPriestBurningTogether
