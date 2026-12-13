import VerifiedTalmud.Catalog
/-! 4:11:5. In the absence of teaching, Rabbi Yehuda’s restrictions and the Sages’ permissions differ exactly when at least one listed situation applies. The answer invokes relatives accompanying the pupil. Including that independent restriction makes agreement possible even when a disputed case also applies. -/
namespace Talmud.YehudaTwoBachelorCases
open Catalog

def words : List String := ["פִּיסְקָא.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "לֹא", "יִרְעֶה", "רַוָוק", "אֶת", "הַבְּהֵמָה", "וְלֹא", "יִשְׁנוּ", "שְׁנֵי", "רַוָוקִין", "בְּטַלִּית", "אֶחָד", "וַחֲכָמִים", "מַתִּירִין.", "יְאוּת", "אָמַר", "רִבִּי", "יוּדָה.", "מַה", "טַעֲמָא", "דְרַבָּנִין.", "חַס", "וְשָׁלוֹם", "לֹא", "נֶחְשְׁדוּ", "יִשְׂרָאֵל", "לֹא", "עַל", "הַזָּכוֹר", "וְלֹא", "עַל", "הַבְּהֵמָה.", "וְהָתַנִּינָן.", "לֹא", "יְלַמֵּד", "רַוָוק", "סוֹפְרִים.", "מִשֻּׁם", "שֶׁאִמּוֹ", "בָּאָה", "עִמּוֹ", "אֲחוֹתוֹ", "בָאָה", "עִמּוֹ."]

def restrict (strict herd share teach : Bool) := (strict && (herd || share)) || teach

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (h s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 16 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "לֹא", "יִרְעֶה", "רַוָוק", "אֶת", "הַבְּהֵמָה", "וְלֹא", "יִשְׁנוּ", "שְׁנֵי", "רַוָוקִין", "בְּטַלִּית", "אֶחָד", "וַחֲכָמִים", "מַתִּירִין."]) ∧
    (restrict true h s false ≠ restrict false h s false ↔ h = true ∨ s = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

theorem consequence (h s t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 36).take 11 = ["לֹא", "יְלַמֵּד", "רַוָוק", "סוֹפְרִים.", "מִשֻּׁם", "שֶׁאִמּוֹ", "בָּאָה", "עִמּוֹ", "אֲחוֹתוֹ", "בָאָה", "עִמּוֹ."]) ∧
    (restrict true h s t = restrict false h s t ↔ t = true ∨ (h = false ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> cases t <;> decide

end Talmud.YehudaTwoBachelorCases
