import VerifiedTalmud.Catalog
/-! 4:1:1. For the two group sizes Rabbi Yishmael considers, disagreement with the Sages’ visual criterion occurs for two visibly associated stones or three without that association. If visibility is held fixed, one of the two counts always separates the readings. -/
namespace Talmud.MerkulisStonesAndVisibility
open Catalog

def words : List String := ["משנה:", "רִבִּי", "יִשְׁמָעֵאל", "אוֹמֵר", "שָׁלשׁ", "אֲבָנִים", "זוֹ", "בְצַד", "זוֹ", "בְצַד", "מֶרְקוּלִיס", "אֲסוּרוֹת.", "וּשְׁתַּיִם", "מוּתָּרוֹת.", "וַחֲכָמִים", "אוֹמְרִים", "אֶת", "שֶׁהוּא", "נִרְאֶה", "עִמּוֹ", "אָסוּר", "וְאֶת", "שֶׁאֵינוֹ", "נִרְאֶה", "עִמּוֹ", "מוּתָּר:"]

def byCount (n : Nat) := decide (n = 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 2 = ["רִבִּי", "יִשְׁמָעֵאל"]) else
  false

theorem textualCase (n : Nat) (visible : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 10 = ["שָׁלשׁ", "אֲבָנִים", "זוֹ", "בְצַד", "זוֹ", "בְצַד", "מֶרְקוּלִיס", "אֲסוּרוֹת.", "וּשְׁתַּיִם", "מוּתָּרוֹת."] ∧
     (words.drop 16).take 5 = ["אֶת", "שֶׁהוּא", "נִרְאֶה", "עִמּוֹ", "אָסוּר"]) ∧
    ((n = 2 ∨ n = 3) → (byCount n ≠ visible ↔ (n = 2 ∧ visible = true) ∨ (n = 3 ∧ visible = false))) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl|rfl) <;> cases visible <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 12 = ["וַחֲכָמִים", "אוֹמְרִים", "אֶת", "שֶׁהוּא", "נִרְאֶה", "עִמּוֹ", "אָסוּר", "וְאֶת", "שֶׁאֵינוֹ", "נִרְאֶה", "עִמּוֹ", "מוּתָּר:"]) ∧
    ((byCount 2 ≠ v ∨ byCount 3 ≠ v) ∧ ¬(byCount 2 ≠ v ∧ byCount 3 ≠ v)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.MerkulisStonesAndVisibility
