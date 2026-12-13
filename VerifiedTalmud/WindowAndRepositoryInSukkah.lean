import VerifiedTalmud.Catalog
/-! 5:8:8. The comparison in this passage is introduced by a three-word cross-reference. The two linked clauses do not carry the same negation. -/
namespace Talmud.WindowAndRepositoryInSukkah
open Catalog

def words : List String := ["וְחַלּוֹנָהּ", "סְתוּמָה.", "שֶׁלֹּא", "הֶעֱמִידוּ", "אוֹתָהּ", "עַל", "סַכִּינֵיהֶן.", "כַּהִיא", "דְתַנִּינָן", "תַּמָּן.", "הוּא", "הָיָה", "נִקְרָא", "בֵּית", "הַחִילְפוֹת.", "שֶׁשָּׁם", "הָיוּ", "גּוֹנְזִין", "אֶת", "הַסַּכִּינִין."]

def refs := (List.range words.length).filter fun i => (words.drop i).take 3 = (words.drop 7).take 3

theorem contrast  :
    ((words.drop 0).take 2 = ["וְחַלּוֹנָהּ", "סְתוּמָה."] ∧
     (words.drop 7).take 3 = ["כַּהִיא", "דְתַנִּינָן", "תַּמָּן."] ∧
     (words.drop 10).take 5 = ["הוּא", "הָיָה", "נִקְרָא", "בֵּית", "הַחִילְפוֹת."]) ∧
    (refs = [7] ∧ words.length = 20) := by
  refine ⟨by decide, ?_⟩
  decide

theorem identify (n : Nat) :
    ((words.drop 2).take 5 = ["שֶׁלֹּא", "הֶעֱמִידוּ", "אוֹתָהּ", "עַל", "סַכִּינֵיהֶן."] ∧
     (words.drop 10).take 5 = ["הוּא", "הָיָה", "נִקְרָא", "בֵּית", "הַחִילְפוֹת."] ∧
     (words.drop 15).take 5 = ["שֶׁשָּׁם", "הָיוּ", "גּוֹנְזִין", "אֶת", "הַסַּכִּינִין."]) ∧
    ((words.take 7).count (words[2]!) = 1 ∧ (words.drop 10).count (words[2]!) = 0 ∧ ((words.drop 10).take n = (words.drop 10).take 5 → n = 5)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have m := congrArg List.length h
  simp [List.length_take, words] at m
  omega

end Talmud.WindowAndRepositoryInSukkah
