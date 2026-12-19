import VerifiedTalmud.Catalog
/-! 20:3:4. Record each activity with its stated category. Soaking and rubbing the same material do not receive the same classification. The raised-straw case is specifically for the purpose of separating chaff. Both methods receive the same explanation. -/
namespace Talmud.VetchAndTwoWaysOfSifting
open Catalog

def words : List String := ["אֵין", "שׁוֹרִין", "אֶת", "הַכַּרְשִׁינִין.", "מִשּׁוּם", "בּוֹרֵר.", "וְאֵין", "שָׁפִין", "אוֹתָן.", "מִשּׁוּם", "דָּשׁ.", "אֵין", "כּוֹבְרִין", "אֶת", "הַתֶּבֶן", "בַּכְּבָרָה", "וְלֹא", "יִתְּנֶנָּהּ", "בְמָקוֹם", "גָּבוֹהַּ", "בִּשְׁבִיל", "שֶׁיֵּרֵד", "הַמּוֹץ.", "מִשּׁוּם", "מְרַקֵּיד."]

inductive Action where
  | soak | rub | sieve | raiseStraw
  deriving DecidableEq
inductive Labor where
  | sort | thresh | sift
  deriving DecidableEq
def labor : Action → Labor
  | .soak => .sort
  | .rub => .thresh
  | .sieve | .raiseStraw => .sift

theorem textualCase (a : Action) :
    ((words.drop 0).take 4 = ["אֵין", "שׁוֹרִין", "אֶת", "הַכַּרְשִׁינִין."] ∧
     (words.drop 4).take 2 = ["מִשּׁוּם", "בּוֹרֵר."] ∧
     (words.drop 6).take 3 = ["וְאֵין", "שָׁפִין", "אוֹתָן."] ∧
     (words.drop 9).take 2 = ["מִשּׁוּם", "דָּשׁ."]) ∧
    ((labor a = .sort ↔ a = .soak) ∧ (labor a = .thresh ↔ a = .rub)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Action) :
    ((words.drop 11).take 5 = ["אֵין", "כּוֹבְרִין", "אֶת", "הַתֶּבֶן", "בַּכְּבָרָה"] ∧
     (words.drop 16).take 7 = ["וְלֹא", "יִתְּנֶנָּהּ", "בְמָקוֹם", "גָּבוֹהַּ", "בִּשְׁבִיל", "שֶׁיֵּרֵד", "הַמּוֹץ."] ∧
     (words.drop 23).take 2 = ["מִשּׁוּם", "מְרַקֵּיד."]) ∧
    (labor a = .sift ↔ a = .sieve ∨ a = .raiseStraw) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.VetchAndTwoWaysOfSifting
