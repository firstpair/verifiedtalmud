import VerifiedTalmud.Catalog
/-! 2:5:4. The first flag marks the suspected wife, the second the view that generalizes her case. On that view, as she is put under curse and oath, so is everyone who swears. The first flag marks rollover of oaths, the second curse and oath. The restricting view learns rollover of oaths from her case but not curse and oath. -/
namespace Talmud.RolloverButNotCurseFromSota
open Catalog

def words : List String := ["אִית", "תַּנָּיֵי", "תַנֵּי.", "מַה", "זוֹ", "בְּאָלָה", "וּבִשְׁבוּעָה", "אַף", "כָּל", "הַנִּשְׁבָּעִין", "בְּאָלָה", "וּבִשְׁבוּעָה.", "וְאִית", "תַּנָּיֵי", "תַנֵּי.", "זוֹ", "בְּאָלָה", "וּבִשְׁבוּעָה", "וְאֵין", "כָּל", "הַנִּשְׁבָּעִין", "בְּאָלָה", "וּבִשְׁבוּעָה.", "הֲווֹ", "בָּעֵיי", "מֵימַר.", "מָּאן", "דָּמַר.", "[מַה]", "זוֹ", "בְּאָלָה", "וּבִשְׁבוּעָה", "אַף", "כָּל", "הַנִּשְׁבָּעִין", "בְּאָלָה", "וּבִשְׁבוּעָה", "נִיחָא.", "מָּאן", "דָּמַר.", "זוֹ", "בְּאָלָה", "וּבִשְׁבוּעָה", "וְאֵין", "כָּל", "הַנִּשְׁבָּעִין", "בְּאָלָה", "וּבִשְׁבוּעָה.", "לְגִילְגּוּל", "אַתְּ", "לָמֵד.", "לְאָלָה", "וְלִשְׁבוּעָה", "אֵין", "אַתְּ", "לָמֵד.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "מַה", "זוֹ", "בְּאָמֵן", "וְאָמֵן.", "אַף", "כָּל", "הַנִּשְׁבָּעִין", "בְּאָמֵן", "וְאָמֵן.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "זוֹ", "בְּאָמֵן", "וְאָמֵן.", "וְאֵין", "כָּל", "הַנִּשְׁבָּעִין", "בְּאָמֵן", "אָמֵן.", "הֲווֹ", "בָּעֵיי", "מֵימַר.", "מָּאן", "דָּמַר.", "[מַזּוֹ]", "בְּאָמֵן", "אָמֵן", "אַף", "כָּל", "הַנִּשְׁבָּעִין", "בְּאָמֵן", "אָמֵן.", "נִיחָא.", "מָאן", "דָּמַר.", "זוֹ", "בְּאָמֵן", "אָמֵן", "וְאֵין", "כָּל", "הַנִּשְׁבָּעִין", "בְּאָמֵן", "וְאָמֵן.", "כְּלוּם", "לָמְדוּ", "גִילְגּוּל", "שְׁבוּעָה", "לֹא", "מִסּוֹטָה.", "לְגִילְגּוּל", "אַתְּ", "לָמֵד.", "לְאָמֵן", "וּלְאָמֵן", "אֵין", "אַתְּ", "לָמֵד."]

abbrev underCurse (sotah generalized : Bool) : Bool := sotah || generalized
abbrev learned (rollover curse : Bool) : Bool := rollover && !curse

theorem textualCase (g : Bool) :
    ((words.drop 3).take 9 = ["מַה", "זוֹ", "בְּאָלָה", "וּבִשְׁבוּעָה", "אַף", "כָּל", "הַנִּשְׁבָּעִין", "בְּאָלָה", "וּבִשְׁבוּעָה."]) ∧
    (underCurse true g = true ∧ underCurse false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (c : Bool) :
    ((words.drop 48).take 8 = ["לְגִילְגּוּל", "אַתְּ", "לָמֵד.", "לְאָלָה", "וְלִשְׁבוּעָה", "אֵין", "אַתְּ", "לָמֵד."]) ∧
    (learned true c = !c ∧ learned false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RolloverButNotCurseFromSota
