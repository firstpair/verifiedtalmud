import VerifiedTalmud.Catalog
/-! 1:10:1. Keep the two bulls distinct by occasion. Compare the exception for anointing versus vestments with the exceptions for serving versus former High Priest. Use the four classes listed in the model. Other collects shared matters within these comparisons. -/
namespace Talmud.TwoAxesOfHighPriestlyStatus
open Catalog

def words : List String := ["משנה:", "אֵין", "בֵּין", "כֹּהֵן", "מָשׁוּחַ", "בְּשֶׁמֶן", "הַמִּשְׁחָה", "לִמְרוּבֶּה", "בְּגָדִים", "אֶלָּא", "פַּר", "הַבָּא", "עַל", "כָּל", "הַמִּצְוֹת.", "אֵין", "בֵּין", "כֹּהֵן", "שֶׁשִּׁימֵּשׁ", "לְכֹהֵן", "שֶׁעָבַר", "אֶלָּא", "פַּר", "יוֹם", "הַכִּפּוּרִים", "וַעֲשִׂירִית", "הָאֵיפָה:"]

inductive Offering1118 where
  | commandmentsBull | atonementBull | tenth | other
  deriving DecidableEq
open Offering1118
abbrev invest1118 := [commandmentsBull]
abbrev active1118 := [atonementBull,tenth]

theorem textualCase (o : Offering1118) :
    ((words.drop 1).take 14 = ["אֵין", "בֵּין", "כֹּהֵן", "מָשׁוּחַ", "בְּשֶׁמֶן", "הַמִּשְׁחָה", "לִמְרוּבֶּה", "בְּגָדִים", "אֶלָּא", "פַּר", "הַבָּא", "עַל", "כָּל", "הַמִּצְוֹת."] ∧
     (words.drop 15).take 12 = ["אֵין", "בֵּין", "כֹּהֵן", "שֶׁשִּׁימֵּשׁ", "לְכֹהֵן", "שֶׁעָבַר", "אֶלָּא", "פַּר", "יוֹם", "הַכִּפּוּרִים", "וַעֲשִׂירִית", "הָאֵיפָה:"]) ∧
    (o ∈ invest1118 → o ∉ active1118) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Offering1118) :
    ((words.drop 15).take 12 = ["אֵין", "בֵּין", "כֹּהֵן", "שֶׁשִּׁימֵּשׁ", "לְכֹהֵן", "שֶׁעָבַר", "אֶלָּא", "פַּר", "יוֹם", "הַכִּפּוּרִים", "וַעֲשִׂירִית", "הָאֵיפָה:"]) ∧
    (o ∈ active1118 ↔ o ≠ commandmentsBull ∧ o ≠ other) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TwoAxesOfHighPriestlyStatus
