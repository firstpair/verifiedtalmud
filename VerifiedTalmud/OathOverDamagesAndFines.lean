import VerifiedTalmud.Catalog
/-! 4:5:1. The flag marks an ox not yet warned, which pays half the damage; the number is the loss. The flags mark a monetary claim and a capital case in court; burning on Yom Kippur carries karet, not death by the court, so money is still owed. -/
namespace Talmud.OathOverDamagesAndFines
open Catalog

def words : List String := ["משנה:", "מַשְׁבִּיעַ", "אֲנִי", "עֲלֵיכֶם", "אִם", "לֹא", "תָבוֹאוּ", "וּתְעִידוּנִי", "שֶׁיֶּשׁ", "לִי", "בְיַד", "פְּלוֹנִי", "נֶזֶק", "וַחֲצִי", "נֶזֶק", "תַשְׁלוּמֵי", "כֶפֶל", "תַּשְׁלוּמֵי", "אַרְבָּעָה", "וַחֲמִשָּׁה", "שֶׁאָנַס", "אִישׁ", "פְּלוֹנִי", "וּפִתָּה", "אֶת", "בִּתִּי", "וְשֶׁהִכַּנִי", "בְנִי", "וְשֶׁחָבַל", "בִּי", "חֲבֵרִי", "וְשֶׁהִדְלִיק", "אֶת", "גְּדִישִׁי", "בְיוֹם", "הַכִּפּוּרִים", "הֲרֵי", "אֵילּוּ", "חַיָיבִין:"]

abbrev damages (tam : Bool) (loss : Nat) : Nat := if tam then loss / 2 else loss
abbrev testimonyOath (monetary capitalInCourt : Bool) : Bool := monetary && !capitalInCourt

theorem textualCase  :
    ((words.drop 12).take 3 = ["נֶזֶק", "וַחֲצִי", "נֶזֶק"]) ∧
    (damages true 10 = 5 ∧ damages false 10 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 5 = ["גְּדִישִׁי", "בְיוֹם", "הַכִּפּוּרִים", "הֲרֵי", "אֵילּוּ"]) ∧
    (testimonyOath true false = true ∧ testimonyOath true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathOverDamagesAndFines
