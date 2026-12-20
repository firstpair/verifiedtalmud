import VerifiedTalmud.Catalog
import VerifiedTalmud.ShiftedTithes
/-! 9:6:1. Treat the payment as wheat of the field in either quality case. This is a feasibility calculation and gives no rule for a harvest below ten. Use wheat from this field. The existing comparison of the readings of Rabbi Meir’s words is stable if the field and kind are unchanged. That stability says nothing about substitute wheat. -/
namespace Talmud.PayingRentFromTheHarvest
open Catalog

def words : List String := ["משנה:", "הַמְקַבֵּל", "שָׂדֶה", "מֵחֲבֵירוֹ", "בַּעֲשֶׂרֶת", "כּוֹר", "חִיטִּים", "לַשָּׁנָה.", "לָקָת", "נוֹתֵן", "לוֹ", "מִתּוֹכָהּ.", "הָיוּ", "חִיטֶּיהָ", "יָפוֹת", "לֹא", "יֹאמַר", "לוֹ", "הֲרֵינִי", "לוֹקֵחַ", "מִן", "הַשּׁוּק", "אֶלָּא", "נוֹתֵן", "לוֹ", "מִתּוֹכָהּ."]
def context9s6p2 : List String := ["הלכה:", "הַמְקַבֵּל", "שָׂדֶה", "מֵחֲבֵירוֹ", "כול׳.", "תַּנֵּי.", "הַמְקַבֵּל", "שָׂדֶה", "מִיִּשְׂרָאֵל", "מְעַשֵּׂר", "וְנוֹתֵן", "לוֹ.", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "וַחֲכָמִים", "אוֹמְרִים.", "בֵּין", "מֵאוֹתוֹ", "הַמִּין", "בֵּין", "מֵאוֹתוֹ", "שָׂדֶה", "תוֹרֵם", "וְנוֹתֵן", "לוֹ.", "אֲבָל", "מִשָּׂדֶה", "אֲחֶרֶת", "אוֹ", "מִמִּין", "אַחֵר", "מְעַשֵּׂר", "וְנוֹתֵן", "לוֹ.", "רִבִּי", "מֵאִיר", "אוֹמֵר.", "אַף", "מֵאוֹתָהּ", "שָׂדֶה", "מֵאוֹתוֹ", "הַמִּין", "תּוֹרֵם", "וְנוֹתֵן", "לוֹ.", "אֲבָל", "מִשָּׂדֶה", "אֲחֵר", "אוֹ", "מִמִּין", "אַחֵר", "אֵין", "מְעַשֵּׂר", "וְנוֹתֵן", "לוֹ."]


def delivered (market : Nat) := 10 - market
def outOfField (harvest market : Nat) := market = 0 ∧ delivered market ≤ harvest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context9s6p2.drop 12).take 3 = ["דִּבְרֵי", "רִבִּי", "מֵאִיר."]) else
  false

theorem tenKor (h : Nat) :
    ((words.drop 4).take 4 = ["בַּעֲשֶׂרֶת", "כּוֹר", "חִיטִּים", "לַשָּׁנָה."] ∧
     (words.drop 8).take 4 = ["לָקָת", "נוֹתֵן", "לוֹ", "מִתּוֹכָהּ."] ∧
     (words.drop 12).take 10 = ["הָיוּ", "חִיטֶּיהָ", "יָפוֹת", "לֹא", "יֹאמַר", "לוֹ", "הֲרֵינִי", "לוֹקֵחַ", "מִן", "הַשּׁוּק"]) ∧
    ((∃ m, outOfField h m) ↔ 10 ≤ h) := by
  refine ⟨by decide, ?_⟩
  simp [outOfField, delivered]

theorem sameProduce :
    (inPassage «rabbi-meir» = true ∧
     (context9s6p2.drop 38).take 8 = ["אַף", "מֵאוֹתָהּ", "שָׂדֶה", "מֵאוֹתוֹ", "הַמִּין", "תּוֹרֵם", "וְנוֹתֵן", "לוֹ."] ∧
     (words.drop 22).take 4 = ["אֶלָּא", "נוֹתֵן", "לוֹ", "מִתּוֹכָהּ."]) ∧
    (∀ n, ShiftedTithes.agrees «rabbi-meir» False False n) := by
  refine ⟨by decide, ?_⟩
  exact (ShiftedTithes.stable False False).2 ⟨id,id⟩

end Talmud.PayingRentFromTheHarvest
