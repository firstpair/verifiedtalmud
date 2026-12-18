import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 12:1:16. Rav conditions his confidence about the strapped sandal on seeing Rabbi Hiyya the elder act.
MODEL: Test what follows from the stated necessary precedent, distinguishing confidence from actual practice and imposing no general validity rule.
-/
namespace Talmud.PlaitedSandalEvidence
open Catalog

def test (v w : Person) (s c p : Prop) := v=«rav» ∧ w=«rabbi-chiyya» ∧ ((c → s) ∧ (p → c))

def attribution16 : List String := ["בְּסַנְדָּל", "שֶׁיֵּשׁ", "לוֹ", "עָקֵב", "כָּשֵׁר.", "תַּמָּן", "אָמְרִין.", "כְּגוֹן", "אִילֵּין", "קנסורס.", "וְרַבָּנִן", "דְּהָכָא", "אָמְרֵי.", "כְּגוֹן", "אִילֵּין", "דִּידָן.", "אָמַר", "רַב.", "אִילוּלֵא", "דְחָמִיי", "רִבִּי", "חִיָיה", "רוֹבָא", "חֲבִיבִי", "חָלַץ", "בְּהָדֵין", "שׁוּרְצִיפָא", "דְשַׁנְצוֹי", "לָא", "הֲוָה", "לִבָּן", "רָב", "עֲלֵיהֶן", "לְמֵיעֲבַד", "כֵּן.", "אָחוֹי", "דְאִימֵּיהּ", "דְּרַב", "כַּהֲנָא", "חָלַץ", "בַּלַּיְלָה", "בְּיָחִיד", "בְּלֵילֵי", "שַׁבָּת", "בְּסַנְדָּל", "שֶׁלַּשַּׁעַם", "וּמֵיעוֹמֵד.", "אָמַר", "רִבִּי", "זְרִיקָה.", "וְלֹא", "רָקְקָה.", "שָׁמַע", "רַב", "וְאָמַר.", "מָאן", "יַעֲבֵד", "דָּא", "אֶלָּא", "אָחוֹי", "דְּאִימֵּיהּ", "דְּרַב", "כַּהֲנָא."]

def participant (p : Person) : Bool :=
  if p = «kahana-unspecified-yerushalmi» then decide ((attribution16.drop 35).take 5 = ["אָחוֹי", "דְאִימֵּיהּ", "דְּרַב", "כַּהֲנָא", "חָלַץ"]) else
  if p = «rabbi-zerika» then decide ((attribution16.drop 48).take 2 = ["רִבִּי", "זְרִיקָה."]) else
  false

theorem criterion (s c p : Prop) (h : test «rav» «rabbi-chiyya» s c p) :
    (participant «kahana-unspecified-yerushalmi» = true ∧
     participant «rabbi-zerika» = true) ∧
    ((p → s) ∧ (¬s → ¬p)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«rabbi-chiyya»] at * <;> grind

theorem boundary (s c : Prop) :
    (participant «kahana-unspecified-yerushalmi» = true ∧
     participant «rabbi-zerika» = true) ∧
    (test «rav» «rabbi-chiyya» s c True ↔ s ∧ c) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«rabbi-chiyya»] at * <;> grind

end Talmud.PlaitedSandalEvidence
