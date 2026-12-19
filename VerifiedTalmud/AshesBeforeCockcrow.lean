import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 1:8:1. Use ordinal positions for the end of the first watch, midnight and the neighborhood of cockcrow. Festivals precede the Day of Atonement and both precede the ordinary reference point. Rebbi Mana asks about exchanging the first two times. Both would still be early. Rebbi Yoḥanan assigns ash removal to the coming day’s service independently of the hour. -/
namespace Talmud.AshesBeforeCockcrow
open Catalog

def words : List String := ["משנה:", "בְּכָל", "יוֹם", "תּוֹרְמִין", "אֶת", "הַמִּזְבֵּחַ", "מִקְּרוֹת", "הַגֶּבֶר", "אוֹ", "בְסָמוּךְ", "לוֹ", "מִלְּפָנָיו", "אוֹ", "מִלְּאַחֲרָיו.", "וּבְיוֹם", "הַכִּפּוּרִים", "מֵחֲצוֹת.", "וּבָרְגָלִים", "מֵאַשְׁמוֹרֶת", "הָרִאשׁוֹנָה.", "לֹא", "הָיְתָה", "קְרוֹת", "הַגֶּבֶר", "מַגַּעַת", "עַד", "שֶׁהָיְתָה", "עֲזָרָה", "מְלֵיאָה", "מִיִּשְׂרָאֵל:"]

def context1s8p2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "מָנָא.", "לֹא", "מִסְתַּבְּרָא.", "דְּלֹא", "יוֹם", "הַכִּפּוּרִים", "מֵאַשְׁמוֹרֶת", "הָרִאשׁוֹנָה.", "וּבָרְגָלִים", "מֵחֲצוֹת.", "שֶׁלֹּא", "יָבוֹאוּ", "לִידֵי", "צִמָּאוֹן.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "תְּרוּמַת", "הַדֶּשֶׁן", "תְּחִילַּת", "עֲבוֹדָה", "שֶׁלְמָחָר", "הִיא.", "וְצָרִיךְ", "לְקַדֵּשׁ", "יָדָיו", "וְרַגְלָיו", "מִן", "הַכִּיּוֹר", "המְשׁוּקָּע", "בַמַּיִם."]
def watch (swap fast : Bool) : Nat := if swap == fast then 1 else 2
def cockcrow : Nat := 3
def inPassage (p : Person) : Bool :=
  if p = «mana-removal-of-ashes» then decide ((context1s8p2.drop 1).take 3 = ["אָמַר", "רִבִּי", "מָנָא."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context1s8p2.drop 17).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase  :
    ((words.drop 6).take 2 = ["מִקְּרוֹת", "הַגֶּבֶר"] ∧
     (words.drop 14).take 6 = ["וּבְיוֹם", "הַכִּפּוּרִים", "מֵחֲצוֹת.", "וּבָרְגָלִים", "מֵאַשְׁמוֹרֶת", "הָרִאשׁוֹנָה."]) ∧
    (watch false false < watch false true ∧ watch false true < cockcrow) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (swap fast : Bool) :
    (inPassage «mana-removal-of-ashes» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 5 = ["לֹא", "הָיְתָה", "קְרוֹת", "הַגֶּבֶר", "מַגַּעַת"]) ∧
    (((context1s8p2.drop 13).take 4 = ["שֶׁלֹּא", "יָבוֹאוּ", "לִידֵי", "צִמָּאוֹן."] ∧ (context1s8p2.drop 20).take 6 = ["תְּרוּמַת", "הַדֶּשֶׁן", "תְּחִילַּת", "עֲבוֹדָה", "שֶׁלְמָחָר", "הִיא."]) ∧ (watch true true < watch true false ∧ watch swap fast < cockcrow)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases swap <;> cases fast <;> decide

end Talmud.AshesBeforeCockcrow
