import VerifiedTalmud.Catalog
/-! 1:2:4–5. The gloss identifies clearing as the common action in the two settings. Starting with the shoe on the last, removal alone is allowed. A plan including replacement exceeds the permission. -/
namespace Talmud.ClearingAndTheLimitsOfPublicNeeds
open Catalog

def paragraph4 : List String := ["וְחוֹטְטִין", "אוֹתָן.", "גָּרְפִין", "לוֹן.", "כַּיי", "דְתַנִּינָן", "תַּמָּן.", "הַחוֹטֵט", "בַּצִּינּוֹר", "לְקַבֵּל", "צְרוֹרוֹת."]
def paragraph5 : List String := ["וְעוֹשִׂין", "כָּל", "צוֹרְכֵי", "הָרַבִּים.", "אֵילּוּ", "הֵן", "צוֹרְכֵי", "הָרַבִּים.", "דָּנִין", "דִּינֵי", "מָמוֹנוֹת", "וְדִינֵי", "נְפָשׁוֹת", "דִּינֵי", "מַכּוֹת.", "וּפוֹדִין", "אֶת", "הַשְּׁבוּיִין", "וָעֲרָכִים", "וַחֲרָמִים", "וְהֶקְדֵּישׁוֹת", "וּמַשְׁקִין", "אֵת", "הַסּוֹטָה", "וְשׂוֹרְפִין", "אֶת", "הַפָּרָה", "וְעוֹרְפִין", "עֶגְלָה", "עֲרוּפָה", "וְרוֹצְעִין", "עֶבֶד", "עִבְרִי", "וּמְטָהֲרִין", "אֵת", "הַמְּצוֹרָע", "וּמְפָרְקִין", "אֶת", "הַמִּנְעָל", "מֵעַל", "גַּבֵּי", "הָאֵימוּם", "אֲבָל", "לֹא", "מַחֲזִירִין", "אוֹתוֹ."]

def words : List String := paragraph4 ++ paragraph5
abbrev gloss507 := [("channel","clear"),("pipe","clear")]
abbrev shoe507 (onLast putBack : Bool) := onLast && !putBack

theorem textualCase  :
    ((words.drop 0).take 4 = ["וְחוֹטְטִין", "אוֹתָן.", "גָּרְפִין", "לוֹן."] ∧
     (words.drop 7).take 4 = ["הַחוֹטֵט", "בַּצִּינּוֹר", "לְקַבֵּל", "צְרוֹרוֹת."]) ∧
    (gloss507.map Prod.snd = ["clear","clear"] ∧ gloss507.map Prod.fst = ["channel","pipe"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 11).take 4 = ["וְעוֹשִׂין", "כָּל", "צוֹרְכֵי", "הָרַבִּים."] ∧
     (words.drop 47).take 10 = ["וּמְפָרְקִין", "אֶת", "הַמִּנְעָל", "מֵעַל", "גַּבֵּי", "הָאֵימוּם", "אֲבָל", "לֹא", "מַחֲזִירִין", "אוֹתוֹ."]) ∧
    (shoe507 true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ClearingAndTheLimitsOfPublicNeeds
