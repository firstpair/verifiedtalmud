import VerifiedTalmud.Catalog
/-! 5:3:3–4. The first flag says the trader really bought produce; the second that this is known. When the purchase is not known the investor has only a complaint; when it is known, he extracts his share by force. The first flag says a partner wants to store the produce to age it; the second that it is the eve of the Sabbatical year. Ordinarily the other may stop him, but not on the eve of the Sabbatical year, when both bought for that purpose. -/
namespace Talmud.ProduceBoughtForHalfTheGain
open Catalog

def paragraph3 : List String := ["תַּנֵּי.", "הַנּוֹתֵן", "מָעוֹת", "לַחֲבֵירוֹ", "לִיקַּח", "בָּהֶן", "פֵּירוֹת", "לְמַחֲצִית", "וְאָמַר.", "לֹא", "לָקַחְתִּי.", "אֵין", "לוֹ", "עָלָיו", "אֶלָּא", "תִּרְעוֹמֶת.", "וְאִם", "יָדוּעַ", "שֶׁלָּקַח", "הֲרֵי", "זֶה", "מוֹצִיא", "מִמֶּנּוּ", "עַל", "כּוֹרְחוֹ."]
def paragraph4 : List String := ["הַנּוֹתֵן", "מָעוֹת", "לַחֲבֵירוֹ", "לִיקַּח", "בָּהֶן", "פֵּירוֹת", "לְמַחֲצִית", "שָׂכָר.", "רָצָה", "אֶחָד", "מֵהֶן", "לְיַישְּׁנָן", "חֲבֵירוֹ", "מְעַכֵּב", "עַל", "יָדוֹ.", "אִם", "הָיָה", "עֶרֶב", "שְׁבִיעִית", "אֵין", "חֲבֵירוֹ", "מְעַכֵּב", "עַל", "יָדוֹ", "שֶׁשְּׁנֵיהֶן", "עַל", "מְנָת", "כֵּן", "לְקָחוּם."]

def words : List String := paragraph3 ++ paragraph4
abbrev investorRecovers (traderBought knownToHaveBought : Bool) : Bool := traderBought && knownToHaveBought
abbrev partnerMayBlockAging (wantsToAge eveOfSabbatical : Bool) : Bool := wantsToAge && !eveOfSabbatical

theorem textualCase (b : Bool) :
    ((words.drop 11).take 5 = ["אֵין", "לוֹ", "עָלָיו", "אֶלָּא", "תִּרְעוֹמֶת."]) ∧
    (investorRecovers b false = false ∧ investorRecovers true true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (w : Bool) :
    ((words.drop 41).take 7 = ["אִם", "הָיָה", "עֶרֶב", "שְׁבִיעִית", "אֵין", "חֲבֵירוֹ", "מְעַכֵּב"]) ∧
    (partnerMayBlockAging true false = true ∧ partnerMayBlockAging w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ProduceBoughtForHalfTheGain
