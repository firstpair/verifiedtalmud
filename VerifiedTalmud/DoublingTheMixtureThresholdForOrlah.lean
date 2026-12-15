import VerifiedTalmud.Catalog
/-! 2:1:16. Count the permitted part separately from the single restricted unit in the mixture. Scale amounts in common integral units. Apply the stricter ratio to both vineyard mixtures and orlah in this passage. -/
namespace Talmud.DoublingTheMixtureThresholdForOrlah
open Catalog

def words : List String := ["הֶעָרְלָה", "וְכִלְאֵי", "כֶּרֶם", "עוֹלִין", "בְּאֶחָד", "וּמָאתַיִים.", "מְנַיִין", "שֶׁהֵן", "עוֹלִין.", "כְּתִיב", "מְלֵיאָה", "מְלֵיאָה", "מַה", "מְלֵיאָה", "שֶׁנֶּאֱמַר", "לְהַלָּן", "עוֹלָה", "אַף", "כָּאן", "עוֹלָה.", "אִי", "מַה", "כָאן", "מֵאָה", "אַף", "כָָּאן", "מֵאָה.", "לְפִי", "שֶׁכָּפַל", "הַכָּתוּב", "אִיסּוּרוֹ", "שִׁינּוּ", "חֲכָמִים", "חִייוּבוֹ.", "עַד", "כְּדוֹן", "כִּלְאֵי", "הַכֶּרֶם", "עָרְלָה", "מְנַיִין.", "מַה", "זוֹ", "אִיסּוּר", "הֲנָיָיה", "אַף", "זוֹ", "אִיסּוּר", "הֲנָיָיה.", "מַה", "זוֹ", "עוֹלָה", "אַף", "זוֹ", "עוֹלָה."]

abbrev lift71 (ratio clean restricted : Nat) := ratio * restricted ≤ clean

theorem textualCase (c : Nat) :
    ((words.drop 0).take 6 = ["הֶעָרְלָה", "וְכִלְאֵי", "כֶּרֶם", "עוֹלִין", "בְּאֶחָד", "וּמָאתַיִים."] ∧
     (words.drop 20).take 7 = ["אִי", "מַה", "כָאן", "מֵאָה", "אַף", "כָָּאן", "מֵאָה."]) ∧
    ((lift71 100 c 1 ∧ ¬ lift71 200 c 1) ↔ 100 ≤ c ∧ c < 200) := by
  refine ⟨by decide, ?_⟩
  unfold lift71
  omega

theorem consequence (c r : Nat) :
    ((words.drop 27).take 7 = ["לְפִי", "שֶׁכָּפַל", "הַכָּתוּב", "אִיסּוּרוֹ", "שִׁינּוּ", "חֲכָמִים", "חִייוּבוֹ."] ∧
     (words.drop 48).take 6 = ["מַה", "זוֹ", "עוֹלָה", "אַף", "זוֹ", "עוֹלָה."]) ∧
    (lift71 200 (2*c) r ↔ lift71 100 c r) := by
  refine ⟨by decide, ?_⟩
  unfold lift71
  omega

end Talmud.DoublingTheMixtureThresholdForOrlah
