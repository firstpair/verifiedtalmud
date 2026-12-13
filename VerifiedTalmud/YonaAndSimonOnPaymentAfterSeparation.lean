import VerifiedTalmud.Catalog
/-! 5:8:5. Hold the assessment fixed and record the value conveyed and the payment received. Under the teaching transmitted from Rabbi Yehoshua ben Levi, detached and attached produce have matching records only at value zero. For a positive assessment the amount delivered alone is uninformative about attachment. A positive return payment identifies the detached purchase in the comparison. -/
namespace Talmud.YonaAndSimonOnPaymentAfterSeparation
open Catalog

def words : List String := ["רִבִּי", "יוֹנָה", "רִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "הַלּוֹקֵחַ", "פֵּירוֹת", "תְּלוּשִׁין", "מִן", "הַגּוֹי", "מַפְרִישׁ", "תְּרוּמָה", "וּתְרוּמַת", "מַעֲשֵׂר", "מֵהֲלָכָה", "וְנוֹתְנָן", "לַשֵּׁבֶט", "וְנוֹתֵן", "דָּמִים", "מִן", "הַשֵּׁבֶט.", "הַלּוֹקֵחַ", "פֵּירוֹת", "מְחוּבָּרִין", "מִן", "הַגּוֹי", "מַפְרִישׁ", "תְּרוּמָה", "וּתְרוּמַת", "מַעֲשֵׂר", "מֵהֲלָכָה", "וְנוֹתְנָן", "לַשֵּׁבֶט", "וְאֵינוֹ", "נוֹטֵל", "דָּמִים", "מִן", "הַשֵּׁבֶט.", "מַה", "טַעַם", "כִּי", "תִקְחוּ", "מֵאֵת", "בְּנֵי", "יִשְׂרָאֵל.", "מֵאֵת", "בְּנֵי", "יִשְׂרָאֵל", "אַתְּ", "מוֹצִיא", "וְאֵין", "אַתְּ", "מוֹצִיא", "מִיַּד", "מַכָּרֵי", "כְהוּנָּה", "וּלְוִיָיה.", "וַאֲתְיָא", "כַּיי", "דָּמַר", "רִבִּי", "לָעְזָר", "כִּי", "תִקְחוּ", "מֵאֵת", "בְּנֵי", "יִשְׂרָאֵל.", "מֵאֵת", "בְּנֵי", "יִשְׂרָאֵל", "אַתְּ", "מוֹצִיא", "וְאֵין", "אַתְּ", "מוֹצִיא", "מִיַּד", "הַגּוֹי."]

def transfer (detached : Bool) (due : Nat) := (due, if detached then due else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-simon» then decide ((words.drop 2).take 2 = ["רִבִּי", "סִימוֹן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 5).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 9).take 5 = ["הַלּוֹקֵחַ", "פֵּירוֹת", "תְּלוּשִׁין", "מִן", "הַגּוֹי"] ∧
     (words.drop 25).take 5 = ["הַלּוֹקֵחַ", "פֵּירוֹת", "מְחוּבָּרִין", "מִן", "הַגּוֹי"] ∧
     (words.drop 37).take 5 = ["וְאֵינוֹ", "נוֹטֵל", "דָּמִים", "מִן", "הַשֵּׁבֶט."]) ∧
    (transfer true n = transfer false n ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  simp [transfer]

theorem consequence (d : Bool) (n : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 14).take 7 = ["מַפְרִישׁ", "תְּרוּמָה", "וּתְרוּמַת", "מַעֲשֵׂר", "מֵהֲלָכָה", "וְנוֹתְנָן", "לַשֵּׁבֶט"] ∧
     (words.drop 37).take 5 = ["וְאֵינוֹ", "נוֹטֵל", "דָּמִים", "מִן", "הַשֵּׁבֶט."]) ∧
    (n > 0 → (transfer d n).1 = n ∧ ((transfer d n).2 > 0 ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> simp [transfer]

end Talmud.YonaAndSimonOnPaymentAfterSeparation
