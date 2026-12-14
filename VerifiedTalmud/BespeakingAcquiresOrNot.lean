import VerifiedTalmud.Catalog
/-! 2:2:2. The first flag marks that the bespeaking acquired and the second a brother born after the first died. If it did not acquire, he may marry the wife of a brother not in his world. The first flag marks that the bespeaking acquired and the second that the second widow is bound to him through it. Rebbi Simeon is read as Simeon bar Yoḥai, the tanna of the mishna. -/
namespace Talmud.BespeakingAcquiresOrNot
open Catalog

def words : List String := ["הלכה:", "שְׁנֵי", "אַחִים", "וּמֵת", "אֶחָד", "מֵהֶן", "כול׳.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "הַמַּאֲמָר", "אוֹ", "קוֹנֶה", "אוֹ", "לֹא", "קוֹנֶה", "וְאַתְּ", "אָמַר", "אָכֵין.", "וּמְיַיבְּמִין", "לְבַעֲלַת", "מַאֲמָר.", "וְחָשׁ", "לוֹמַר", "שֶׁמָּא", "לֹא", "קָנָה", "מַאֲמָר", "וְנִמְצָא", "מִתְחַיֵיב", "עָלֶיהָ", "מִשֵּׁם", "אֵשֶׁת", "אָחִיו", "שֶׁלֹּא", "הָיָה", "בְעוֹלָמוֹ.", "וְחוֹלְצִין", "לְבַעֲלַת", "מַאֲמָר.", "וְחָשׁ", "לוֹמַר", "שֶׁמָּא", "קָנָה", "מַאֲמָר", "וְנִמְצֵאת", "הַשְּׁנִיָיה", "זְקוּקָה", "לוֹ.", "הֲוֵויי", "מַה", "דְאָמַר", "רִבִּי", "שִׁמְעוֹן", "עַל", "רֵישֵׁיהּ."]

abbrev safeYibbum (acquires bornAfter : Bool) := acquires || !bornAfter
abbrev safeHalitza (acquires secondBound : Bool) := !(acquires && secondBound)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 13 = ["שֶׁמָּא", "לֹא", "קָנָה", "מַאֲמָר", "וְנִמְצָא", "מִתְחַיֵיב", "עָלֶיהָ", "מִשֵּׁם", "אֵשֶׁת", "אָחִיו", "שֶׁלֹּא", "הָיָה", "בְעוֹלָמוֹ."]) ∧
    (safeYibbum a b = false ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 42).take 7 = ["שֶׁמָּא", "קָנָה", "מַאֲמָר", "וְנִמְצֵאת", "הַשְּׁנִיָיה", "זְקוּקָה", "לוֹ."]) ∧
    (safeHalitza a s = false ↔ a = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

end Talmud.BespeakingAcquiresOrNot
