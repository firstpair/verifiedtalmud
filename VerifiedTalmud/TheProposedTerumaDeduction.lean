import VerifiedTalmud.Catalog
/-! 1:1:20. Check the two words introducing what others proposed after the direction concerning ordinary food. Use nonnegative prices in a common unit, assuming the heave price does not exceed the ordinary amount. This is a consequence of the proposed interpretation only. -/
namespace Talmud.TheProposedTerumaDeduction
open Catalog

def words : List String := ["חַד", "בַּר", "נַשׁ", "סְאַב", "לְחַד", "כֹּהֵן.", "אֲתַא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "יִצְחָק", "וְאוֹכְלֵיהּ", "חוּלִין.", "סָבְרִין", "מֵימַר", "שֶׁיּוֹצְאִין", "לוֹ", "דְמֵי", "תְרוּמָה", "מִתּוֹכָם."]

abbrev transition := (words.drop 13).take 2
abbrev net (ordinary heave : Nat) := ordinary - heave

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 9).take 2 = ["רִבִּי", "יִצְחָק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 6).take 7 = ["אֲתַא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "יִצְחָק", "וְאוֹכְלֵיהּ", "חוּלִין."] ∧
     (words.drop 13).take 2 = ["סָבְרִין", "מֵימַר"]) ∧
    (transition = ["סָבְרִין","מֵימַר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h o : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 15).take 5 = ["שֶׁיּוֹצְאִין", "לוֹ", "דְמֵי", "תְרוּמָה", "מִתּוֹכָם."]) ∧
    (h ≤ o → net o h + h = o) := by
  refine ⟨by decide, ?_⟩
  unfold net; omega

end Talmud.TheProposedTerumaDeduction
