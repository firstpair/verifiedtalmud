import VerifiedTalmud.Catalog
/-! 1:1:22. In Rabbi Yonah’s question, recovery costs half the purse. In units of ten thousand, fifty of the original hundred remain. For a positive purse, the recoverable balance equals the cost exactly when the purse is twice the cost. The text asks whether the balance counts as being in hand. -/
namespace Talmud.PurseRecoveryQuestion
open Catalog

def words : List String := ["יָכוֹל", "אִם", "הָיוּ", "לוֹ", "מָעוֹת", "בְּהַר", "הַמֶּלֶךְ", "וּבְקַצְרָה", "מְחַלְלָן", "עֲלֵיהֶן.", "תַּלְמוּד", "לוֹמַר", "וְצַרְתָּ", "הַכֶּסֶף", "בְּיָדְךָ.", "מַהוּ", "בְּיָדְךְ", "בִּרְשׁוּתְךָ.", "רִבִּי", "יוֹנָה", "בָּעֵי", "נָפַל", "כִּיסוֹ", "לְבוֹר", "וּבוֹ", "מֵאָה", "רִיבּוֹ", "וְהָיָה", "יָכוֹל", "לְהוֹצִיא", "חֲמִשִּׁים", "רִיבּוֹא", "לְהַעֲלוֹתָן", "אוֹתָן", "חֲמִשִּׁים", "רִיבּוֹא", "כְּמִי", "שֶׁהֵן", "בִּרְשׁוּתוֹ."]

def net (sum cost : Nat) := sum - cost

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 18).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 21).take 6 = ["נָפַל", "כִּיסוֹ", "לְבוֹר", "וּבוֹ", "מֵאָה", "רִיבּוֹ"] ∧
     (words.drop 27).take 6 = ["וְהָיָה", "יָכוֹל", "לְהוֹצִיא", "חֲמִשִּׁים", "רִיבּוֹא", "לְהַעֲלוֹתָן"]) ∧
    (net 100 50 = 50 ∧ 2 * net 100 50 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s c : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 33).take 6 = ["אוֹתָן", "חֲמִשִּׁים", "רִיבּוֹא", "כְּמִי", "שֶׁהֵן", "בִּרְשׁוּתוֹ."]) ∧
    (0 < s → (net s c = c ↔ s = 2*c)) := by
  refine ⟨by decide, ?_⟩
  unfold net
  omega

end Talmud.PurseRecoveryQuestion
