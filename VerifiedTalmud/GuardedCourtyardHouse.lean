import VerifiedTalmud.Catalog
/-! 3:3:2–3. The flags record a guard sitting at the entrance and guarding. A true flag means the place resembles a house, which by Torah law makes produce liable to tithes. -/
namespace Talmud.GuardedCourtyardHouse
open Catalog

def paragraph2 : List String := ["הלכה:", "וְאֵי", "זוֹ", "הִיא", "חָצֵר.", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל", "אוֹמֵר", "כָּל", "שֶׁהַשּׁוֹמֵר", "יוֹשֵׁב", "עַל", "פִּיתְחָהּ", "וּמְשַׁמֵּר."]
def paragraph3 : List String := ["רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "בְּשֵׁם", "רִבִּי", "יוֹנָתָן", "כּוּלְּהוֹן", "מִן", "הַבַּיִת", "לָמְדוּ.", "בַּיִת", "טוֹבֵל", "דְּבַר", "תּוֹרָה", "אָמַר", "בִּיעַרְתִּי", "הַקּוֹדֶשׁ", "מִן", "הַבַּיִת."]

def words : List String := paragraph2 ++ paragraph3
abbrev courtyard (sits guards : Bool) := sits && guards
abbrev obligates (likeHouse : Bool) := likeHouse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 7).take 1 = ["יִשְׁמָעֵאל"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 16).take 3 = ["שְׁמוּאֵל", "בַּר", "נַחְמָן"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 21).take 1 = ["יוֹנָתָן"]) else
  false

theorem textualCase (s g : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 9).take 6 = ["כָּל", "שֶׁהַשּׁוֹמֵר", "יוֹשֵׁב", "עַל", "פִּיתְחָהּ", "וּמְשַׁמֵּר."]) ∧
    (courtyard s g = true ↔ s = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 22).take 4 = ["כּוּלְּהוֹן", "מִן", "הַבַּיִת", "לָמְדוּ."] ∧
     (words.drop 26).take 4 = ["בַּיִת", "טוֹבֵל", "דְּבַר", "תּוֹרָה"]) ∧
    (obligates h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.GuardedCourtyardHouse
