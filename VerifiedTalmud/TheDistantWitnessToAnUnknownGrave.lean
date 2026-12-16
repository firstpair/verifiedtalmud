import VerifiedTalmud.Catalog
/-! 7:7:6. Index possible witnesses by natural numbers. The hypothetical is conditional on actual knowledge, distinct from the mere possibility raised by the question. For any cutoff construct a model with a witness beyond it. This formalizes the objection alone, leaving the final compressed-remains explanation open. -/
namespace Talmud.TheDistantWitnessToAnUnknownGrave
open Catalog

def words : List String := ["אֵי", "זֶהוּ", "קֶבֶר", "הַתְּהוֹם.", "כָּל", "שֶׁאֵין", "אָדָם", "זוֹכְרוֹ.", "וְחָשׁ", "לוֹמַר.", "שֶׁמָּא", "אֶחָד", "בְּסוֹף", "הָעוֹלָם", "יוֹדֵעַ.", "בְּחֶזְקַת", "הַחַי", "כַּחַי.", "תְּיפְתָּר", "שֶׁמְצָאוֹ", "קַמְצִיץ."]

abbrev unknown1158 (recalls : Nat → Prop) := ∀ n, ¬ recalls n

theorem textualCase (recalls : Nat → Prop) (w : Nat) :
    ((words.drop 0).take 8 = ["אֵי", "זֶהוּ", "קֶבֶר", "הַתְּהוֹם.", "כָּל", "שֶׁאֵין", "אָדָם", "זוֹכְרוֹ."] ∧
     (words.drop 8).take 7 = ["וְחָשׁ", "לוֹמַר.", "שֶׁמָּא", "אֶחָד", "בְּסוֹף", "הָעוֹלָם", "יוֹדֵעַ."]) ∧
    (recalls w → ¬ unknown1158 recalls) := by
  refine ⟨by decide, ?_⟩
  intro hw h
  exact h w hw

theorem consequence (k : Nat) :
    ((words.drop 4).take 4 = ["כָּל", "שֶׁאֵין", "אָדָם", "זוֹכְרוֹ."] ∧
     (words.drop 10).take 5 = ["שֶׁמָּא", "אֶחָד", "בְּסוֹף", "הָעוֹלָם", "יוֹדֵעַ."]) ∧
    (∃ r : Nat → Prop, (∀ n, n ≤ k → ¬ r n) ∧ ¬ unknown1158 r) := by
  refine ⟨by decide, ?_⟩
  refine ⟨fun n => k < n, ?_, ?_⟩
  · intro n hn
    exact Nat.not_lt.mpr hn
  · intro h
    exact h (k+1) (Nat.lt_succ_self k)

end Talmud.TheDistantWitnessToAnUnknownGrave
