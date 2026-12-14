import VerifiedTalmud.Catalog
/-! 8:3:14. The fifth is modeled as a quarter of the principal, so that it is a fifth of the total. Only the principal is paid here. Rabbi adds the fifth. Rabbi Yirmeya in Rabbi Ami’s name says the Sages agree after the produce was dipped. -/
namespace Talmud.VinegarOfTerumaPayment
open Catalog

def words : List String := ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "הָאוֹכֵל", "כִּלְאֵי", "הַכֶּרֶם", "לוֹקֶה.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "הַכּוֹסֵס", "חִיטֵּי", "תְרוּמָה", "לוֹקֶה.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "הַמְגַמֵּא", "חוֹמֶץ", "שֶׁלְּתְּרוּמָה", "לוֹקֶה.", "הַמְגַמֵּע", "חוֹמֶץ", "שֶׁלִּתְרוּמָה", "מְשַׁלֵּם", "אֶת", "הַקֶּרֶן", "וְאֵינוֹ", "מְשַׁלֵּם", "אֶת", "הַחוֹמֶשׁ.", "הַכּוֹסֵס", "חִיטֵּי", "תְרוּמָה", "מְשַׁלֵּם", "אֶת", "הַקֶּרֶן", "וְאֵינוֹ", "מְשַׁלֵּם", "אֶת", "הַחוֹמֶשׁ.", "רִבִּי", "אוֹמֵר.", "אוֹמֵר", "אֲנִי", "שֶׁהוּא", "מְשַׁלֵּם", "קֶרֶן", "וְחוֹמֶשׁ.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "אִמִּי.", "מוֹדִין", "חֲכָמִים", "לְרִבִּי", "בִּמְגַמֵּע", "חוֹמֶץ", "שֶׁלִּתְרוּמָה", "לְאַחַר", "טִיבֻּלוֹ", "מְשַׁלֵּם", "קֶרֶן", "וְחוֹמֶשׁ.", "שֶׁהַחוֹמֶץ", "מֵשִׁיב", "אֶת", "הַנֶּפֶשׁ."]

def payment (principal fifths : Nat) := principal + fifths * (principal / 4)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 1 = ["אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוֹחָנָן"]) else
  if p = «rabi» then decide ((words.drop 47).take 2 = ["רִבִּי", "אוֹמֵר."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 56).take 1 = ["יִרְמְיָה"]) else
  if p = «rabbi-ammi» then decide ((words.drop 59).take 1 = ["אִמִּי."]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 30).take 7 = ["מְשַׁלֵּם", "אֶת", "הַקֶּרֶן", "וְאֵינוֹ", "מְשַׁלֵּם", "אֶת", "הַחוֹמֶשׁ."]) ∧
    (payment p 0 = p) := by
  refine ⟨by decide, ?_⟩
  unfold payment
  omega

theorem consequence (p : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 49).take 6 = ["אוֹמֵר", "אֲנִי", "שֶׁהוּא", "מְשַׁלֵּם", "קֶרֶן", "וְחוֹמֶשׁ."]) ∧
    (p = 100 → payment p 1 = 125) := by
  refine ⟨by decide, ?_⟩
  unfold payment
  omega

end Talmud.VinegarOfTerumaPayment
