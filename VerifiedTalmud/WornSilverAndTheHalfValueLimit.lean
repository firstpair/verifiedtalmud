import VerifiedTalmud.Catalog
/-! 4:4:2. Use four denars to a sela and two to a shekel. Both the shekel for a worn sela and a quarter shekel for a denar mark half the original amount. Test the inclusive limit for silver coins scaled in fine units. Distinguish circulation at the coin’s reduced value from a transfer to someone expected to use it deceptively. Hold the other restrictions in this baraita fixed. -/
namespace Talmud.WornSilverAndTheHalfValueLimit
open Catalog

def words : List String := ["הלכה:", "וְכַמָּה", "תְהֵא", "הַסֶּלַע", "חֲסֵירָה", "כול׳.", "תַּנֵּי.", "יוֹתֵר", "מִיכֵּן", "מוֹצִיאָהּ", "בְּשָׁוֶה.", "סֶלַע", "עַד", "שֶׁקֶל", "דֵּינָר", "עַד", "רוֹבַע.", "פָּחוֹת", "מִיכֵּן", "אֲפִילוּ", "הוּא", "כְאִיסָּר", "אֵין", "יָכוֹל", "לְהוֹצִיאָהּ.", "הָיְתָה", "יוֹצָא", "עַל", "אֲסֵימוֹן", "בְּסֶלַע", "וְעַל", "הַמַּטְבֵּעַ", "בְּשֶׁקֶל.", "עַל", "אֲסֵימוֹן", "בְּשֶׁקֶל", "וְעַל", "הַמַּטְבֵּעַ", "בְּסֶלַע.", "אֵין", "לוֹ", "אֶלָּא", "צוּרַת", "הַמַּטְבֵּעַ.", "לֹא", "יִתְּנָהּ", "לֹא", "לְחָרַם", "וְלֹא", "לְהָרַג", "מִפְּנֵי", "שֶׁמְרַמִּין", "בָּהּ", "אֶת", "אֲחֵרִים.", "אֶלָּא", "נוֹקְבָהּ", "וְתוֹלָהּ", "בְצַוָאר", "בְּנוֹ.", "בַּמֶּה", "דְבָרִים", "אֲמוּרִים.", "בְּדֵינָרִין", "וּבִסְלָעִין.", "אֲבָל", "בְּדֵינָר", "זָהָב", "וּבְמַטְבֵיעוֹת", "כֶּסֶף", "מוֹצִיאִין", "בְּשָׁוֵייהֶן.", "כְּשֵׁם", "שֶׁמּוֹצִיאִין", "לַחוּלִין", "כָּךְ", "מוֹצִיאִין", "לְמַעֲשֵׂר", "שֵׁינִי.", "וּבִלְבַד", "שֶׁלֹּא", "יִתְכַּוֵּין", "לְהוֹצִיאָן."]

def spend (face remains : Nat) := decide (face ≤ 2*remains)
def possibleUse (spendable fraud : Bool) := spendable && !fraud

theorem textualCase (u : Nat) :
    ((words.drop 11).take 6 = ["סֶלַע", "עַד", "שֶׁקֶל", "דֵּינָר", "עַד", "רוֹבַע."]) ∧
    (0 < u → spend (2*u) u = true ∧ spend (2*u) (u-1) = false) := by
  refine ⟨by decide, ?_⟩
  simp [spend] <;> omega

theorem consequence (usable : Bool) :
    ((words.drop 44).take 11 = ["לֹא", "יִתְּנָהּ", "לֹא", "לְחָרַם", "וְלֹא", "לְהָרַג", "מִפְּנֵי", "שֶׁמְרַמִּין", "בָּהּ", "אֶת", "אֲחֵרִים."]) ∧
    (possibleUse usable true = false ∧ possibleUse usable false = usable) := by
  refine ⟨by decide, ?_⟩
  cases usable <;> decide

end Talmud.WornSilverAndTheHalfValueLimit
