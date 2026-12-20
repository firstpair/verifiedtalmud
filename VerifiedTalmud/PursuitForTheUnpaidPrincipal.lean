import VerifiedTalmud.Catalog
import VerifiedTalmud.SuccessiveFifths
/-! 9:6:1. After the false oath, combine only principal paid or forgiven. Measure a peruta in positive subdivisions. An outstanding supplement alone does not enter this threshold. Compare only delivery to others. A son claiming simply as the living victim’s son has no special standing here. The two flags mark court authority and heirship. In Jonathan’s restatement the latest supplement becomes principal. Use the earlier scaled model with positive divisor k and the same conditions on witnesses and sacrifice. The first subthreshold test after i steps can be checked without repeated divisions. -/
namespace Talmud.PursuitForTheUnpaidPrincipal
open Catalog

def words : List String := ["משנה:", "הַגּוֹזֵל", "אֶת", "חֲבֵירוֹ", "שָׁוֶה", "פְרוּטָה", "וְנִשְׁבַּע", "לוֹ", "יוֹלִיכֶנּוּ", "אַחֲרָיו", "אֲפִילוּ", "לְמָדַי.", "לֹא", "יִתֵּן", "לֹא", "לִבְנוֹ", "וְלֹא", "לִשְׁלוּחוֹ", "אֲבָל", "נוֹתֵן", "לִשְׁלִיחַ", "בֵּית", "דִּין.", "וְאִם", "מֵת", "יַחֲזִיר", "לְיוֹרְשָׁיו.", "נָתַן", "לוֹ", "אֶת", "הַקֶּרֶן", "וְלֹא", "נָתַן", "לוֹ", "אֶת", "הַחוֹמֶשׁ", "מָחַל", "לוֹ", "עַל", "הַקֶּרֶן", "וְלֹא", "מָחַל", "לוֹ", "עַל", "הַחוֹמֶשׁ", "מָחַל", "לוֹ", "עַל", "זֶה", "וְעַל", "זֶה", "חוּץ", "מִפָּחוֹת", "מִשָּׁוֶה", "פְרוּטָה", "בַקֶּרֶן", "אֵינוֹ", "צָרִיךְ", "לֵילֵךְ", "אַחֲרָיו.", "נָתַן", "לוֹ", "אֶת", "הַחוֹמֶשׁ", "וְלֹא", "נָתַן", "לוֹ", "אֶת", "הַקֶּרֶן", "מָחַל", "לוֹ", "עַל", "הַחוֹמֶשׁ", "וְלֹא", "מָחַל", "לוֹ", "עַל", "הַקֶּרֶן", "מָחַל", "לוֹ", "עַל", "זֶה", "וְעַל", "זֶה", "חוּץ", "מִשָּׁוֶה", "פְרוּטָה", "בַקֶּרֶן", "צָרִיךְ", "לֵילֵךְ", "אַחֲרָיו.", "נָתַן", "לוֹ", "אֶת", "הַקֶרֶן", "וְנִשְׁבַּע", "לוֹ", "עַל", "הַחוֹמֶשׁ", "הֲרֵי", "זֶה", "מְשַׁלֵּם", "חוֹמֶשׁ", "עַל", "חוֹמֶשׁ", "עַד", "שֶׁיִּתְמָעֵט", "הַקֶּרֶן", "פָּחוֹת", "מִשָּׁוֶה", "פְרוּטָה.", "וְכֵן", "בַּפִּקָּדוֹן", "אוֹ", "בִתְשׂוּמֶת", "יָד", "אוֹ", "בְגָזֵל", "אוֹ", "עָשַׁק", "אֶת", "עֲמִיתוֹ", "אוֹ", "מָצָא", "אֲבֵדָה", "וְכִחֵשׁ", "בָּהּ", "וְנִשְׁבַּע", "עַל", "שָׁקֶר", "הֲרֵי", "זֶה", "מְשַׁלֵּם", "קֶרֶן", "וְחוֹמֶשׁ", "וְאָשָׁם."]
def context9s6p2 : List String := ["הלכה:", "הַגּוֹזֵל", "אֶת", "חֲבֵירוֹ", "שָׁוֶה", "פְרוּטָה", "כול׳.", "כֵּינִי", "מַתְנִיתָא.", "עַד", "שֶׁיִּתְמָעֵט", "חוֹמֶשׁ", "הָאַחֲרוֹן", "פָּחוֹת", "מִשָּׁוֶה", "פְרוּטָה.", "אָמַר", "רִבִּי", "יוֹנָתָן.", "בִּנְתִינַת", "הַחוֹמֶשׁ", "נַעֲשֶׂה", "חוֹמֶשׁ", "קֶרֶן.", "לֹא", "אַתְיָא", "אֶלָּא", "בְשָׁעַת", "עֵדִים", "וּבְשָׁעַת", "הַקָּרְבָּן."]


def travel (principal paid forgiven unit : Nat) :=
  unit ≤ principal - paid - forgiven
def delivery (dead court heirs : Bool) := if dead then heirs else court

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((context9s6p2.drop 16).take 3 = ["אָמַר", "רִבִּי", "יוֹנָתָן."]) else
  false

theorem amountLeft (n p f u : Nat) :
    ((words.drop 27).take 9 = ["נָתַן", "לוֹ", "אֶת", "הַקֶּרֶן", "וְלֹא", "נָתַן", "לוֹ", "אֶת", "הַחוֹמֶשׁ"] ∧
     (words.drop 51).take 9 = ["חוּץ", "מִפָּחוֹת", "מִשָּׁוֶה", "פְרוּטָה", "בַקֶּרֶן", "אֵינוֹ", "צָרִיךְ", "לֵילֵךְ", "אַחֲרָיו."] ∧
     (words.drop 84).take 7 = ["חוּץ", "מִשָּׁוֶה", "פְרוּטָה", "בַקֶּרֶן", "צָרִיךְ", "לֵילֵךְ", "אַחֲרָיו."]) ∧
    (0 < u → (travel n p f u ↔ p + f + u ≤ n)) := by
  refine ⟨by decide, ?_⟩
  unfold travel
  omega

theorem recipients (c h : Bool) :
    ((words.drop 12).take 11 = ["לֹא", "יִתֵּן", "לֹא", "לִבְנוֹ", "וְלֹא", "לִשְׁלוּחוֹ", "אֲבָל", "נוֹתֵן", "לִשְׁלִיחַ", "בֵּית", "דִּין."] ∧
     (words.drop 23).take 4 = ["וְאִם", "מֵת", "יַחֲזִיר", "לְיוֹרְשָׁיו."]) ∧
    (delivery false c h ≠ delivery true c h ↔ c ≠ h) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

theorem freshOath (k n i u : Nat) :
    (inPassage «rabbi-yonatan» = true ∧
     (context9s6p2.drop 9).take 7 = ["עַד", "שֶׁיִּתְמָעֵט", "חוֹמֶשׁ", "הָאַחֲרוֹן", "פָּחוֹת", "מִשָּׁוֶה", "פְרוּטָה."] ∧
     (words.drop 95).take 16 = ["וְנִשְׁבַּע", "לוֹ", "עַל", "הַחוֹמֶשׁ", "הֲרֵי", "זֶה", "מְשַׁלֵּם", "חוֹמֶשׁ", "עַל", "חוֹמֶשׁ", "עַד", "שֶׁיִּתְמָעֵט", "הַקֶּרֶן", "פָּחוֹת", "מִשָּׁוֶה", "פְרוּטָה."]) ∧
    (0 < k → (SuccessiveFifths.after «rabbi-yonatan» k n (i+1) < u ↔ n < u*k^(i+1))) := by
  refine ⟨by decide, ?_⟩
  intro hk
  rw [← Nat.not_le, SuccessiveFifths.threshold k n (i+1) u hk, Nat.not_le]

end Talmud.PursuitForTheUnpaidPrincipal
