import VerifiedTalmud.Catalog
/-! 2:4:2. Rav Jehudah (Rav Yehuda bar Yeḥezkel): only chicks tied together at their wings. The first flag says they are tied at the wings, the second that they lie behind a fence; then the owner placed them there and the finder may not touch them. Rebbi Ba bar Zavda is taken as the catalog’s Rebbi Abba bar Zavda (Ba is the Jerusalem Talmud’s short form of Abba). The flags say the ring was taken, put back, and that the owner came in the meantime. Rav told him he had not acted well, and that putting it back would not help: the owner may have come, not found it, and despaired. -/
namespace Talmud.RingCoveredInABox
open Catalog

def words : List String := ["הלכה:", "מָצָא", "אַחַר", "הַגַּפָּה", "כול׳.", "רַב", "יְהוּדָה", "אָמַר.", "וּבִלְבַד", "גּוֹזָלוֹת", "מְקוּשָּׁרִין", "בְּכַנְפֵיהֶן.", "רִבִּי", "בָּא", "בַּר", "זַבְדָּא", "אַשְׁכַּח", "חֲמָר", "מִכְסֵי", "בַחֲפִיסָה", "וְנַסְתֵּיהּ.", "אֲזַל", "שְׁאַל", "לְרַב.", "אֲמַר", "לֵיהּ.", "לָא", "עֲבַדְתָּ", "טָבוֹת.", "אֲמַר", "לֵיהּ.", "חַזְרֵיהּ.", "אֲמַר", "לֵיהּ.", "לָא.", "דְּנֵימַר", "אֲתַא", "מָרֵיהּ", "בְּעֵי", "לֵיהּ", "וְלָא", "אַשְׁכְּחֵיהּ", "וְאִיתְיַיאַשׁ", "מִינֵּיהּ."]

abbrev mustLeave (tiedAtWings behindFence : Bool) : Bool := tiedAtWings && behindFence
abbrev ownerRecovers (taken putBack ownerCameMeanwhile : Bool) : Bool := !taken || (putBack && !ownerCameMeanwhile)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 2 = ["רַב", "יְהוּדָה"]) else
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 12).take 5 = ["רִבִּי", "בָּא", "בַּר", "זַבְדָּא", "אַשְׁכַּח"]) else
  if p = «rav» then decide ((words.drop 21).take 3 = ["אֲזַל", "שְׁאַל", "לְרַב."]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 3 = ["וּבִלְבַד", "גּוֹזָלוֹת", "מְקוּשָּׁרִין"]) ∧
    (mustLeave true true = true ∧ mustLeave false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 4 = ["אַשְׁכַּח", "חֲמָר", "מִכְסֵי", "בַחֲפִיסָה"]) ∧
    (ownerRecovers true true true = false ∧ ownerRecovers false p c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.RingCoveredInABox
