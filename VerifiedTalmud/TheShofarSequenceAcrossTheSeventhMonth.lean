import VerifiedTalmud.Catalog
/-! 3:5:3. The repeated three-part formula supplies a straight note on each side of the modulated sound. Represent the modulation as one position. Use the same unit for Jubilee and New Year. The repetition count is a parameter, with no additional required number inferred here. -/
namespace Talmud.TheShofarSequenceAcrossTheSeventhMonth
open Catalog

def words : List String := ["מְנַיִין", "שֶׁהִיא", "פְשׁוּטָה", "לְפָנֶיהָ.", "תַּלְמוּד", "לוֹמַר", "וְהַ‍עֲבַרְתָּ", "שׁוֹפַר.", "וּמְנַיִין", "שֶׁהִיא", "פְשׁוּטָה", "לְאַחֲרֶיהָ.", "תַּלְמוּד", "לוֹמַר", "תַּ‍עֲבִירוּ", "שׁוֹפָר.", "עַד", "כְּדוֹן", "יוֹבֵל.", "רֹאשׁ", "הַשָּׁנָה.", "וְהַ‍עֲבַרְתָּ", "שׁוֹפַר", "תְּרוּעָה", "בַּחוֹדֶשׁ", "הַשְּׁבִיעִי", "בֶּ‍עָשׂוֹר", "לַחוֹדֶשׁ", "בְּיוֹם", "הַכִּפּוּרִים.", "שֶׁאֵין", "תַּלְמוּד", "לוֹמַר", "בַּחוֹדֶשׁ", "הַשְּׁבִיעִי.", "מַה", "תַלְמוּד", "לוֹמַר", "בַּחוֹדֶשׁ", "הַשְּׁבִיעִי.", "אֶלָּא", "מַה", "שֶׁאַתְּ", "עוֹשֶׂה", "בַחוֹדֶשׁ", "הַשְּׁבִיעִי", "כִבְעָשׂוֹר", "לַחוֹדֶשׁ.", "מַה", "כָאן", "תּוֹקֵעַ", "וּמֵרִיעַ", "וְתוֹקֵעַ", "אַף", "כָּאן", "תּוֹקֵעַ", "וּמֵרִיעַ", "וְתוֹקֵעַ."]

inductive Sound1166 where
  | straight | broken
  deriving DecidableEq
open Sound1166
abbrev unit1166 := [straight,broken,straight]
def series1166 (n : Nat) := (List.replicate n unit1166).flatten

theorem textualCase  :
    ((words.drop 0).take 4 = ["מְנַיִין", "שֶׁהִיא", "פְשׁוּטָה", "לְפָנֶיהָ."] ∧
     (words.drop 8).take 4 = ["וּמְנַיִין", "שֶׁהִיא", "פְשׁוּטָה", "לְאַחֲרֶיהָ."] ∧
     (words.drop 48).take 10 = ["מַה", "כָאן", "תּוֹקֵעַ", "וּמֵרִיעַ", "וְתוֹקֵעַ", "אַף", "כָּאן", "תּוֹקֵעַ", "וּמֵרִיעַ", "וְתוֹקֵעַ."]) ∧
    (unit1166.reverse = unit1166 ∧ unit1166[1]? = some broken) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 48).take 10 = ["מַה", "כָאן", "תּוֹקֵעַ", "וּמֵרִיעַ", "וְתוֹקֵעַ", "אַף", "כָּאן", "תּוֹקֵעַ", "וּמֵרִיעַ", "וְתוֹקֵעַ."]) ∧
    ((series1166 n).length = 3*n) := by
  refine ⟨by decide, ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold series1166 at *
    simp [List.replicate_succ, unit1166] at *
    omega

end Talmud.TheShofarSequenceAcrossTheSeventhMonth
