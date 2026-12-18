import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 8:11:5. The two Yoses and Shimon ben Shetach are credited with the glass decree. A proposed answer invokes forgotten practice and renewed agreement.
MODEL: Test a discrete chronology with a strict intermediate lapse. No dates inferred.
-/
namespace Talmud.GlassReenactment
open Catalog

def renewal (a b c : Person) (first last : Nat) :=
  a=«yose-b-yoezer» ∧ b=«yose-b-yochanan» ∧ c=«shimon-b-shetach» ∧
    ∃ t, first<t ∧ t<last

def attribution5 : List String := ["וְהוּא", "הִתְקִין", "שִׁמְעוֹן", "בֶּן", "שֶׁטַח", "שְׁלֹשָׁה", "דְבָרִים.", "שֶׁיְּהֵא", "אָדָם", "נוֹשֵׂא", "וְנוֹתֵן", "בִּכְתוּבַּת", "אִשְׁתּוֹ.", "וְשֶׁיְּהוּ", "הַתִּינּוֹקוֹת", "הוֹלְכִין", "לְבֵית", "הַסֵּפֶר.", "וְהוּא", "הִתְקִין", "טוּמְאָה", "לִכְלֵי", "זְכוּכִית.", "לֹא", "כֵן", "אָמַר", "רִבִּי", "זְעִירָא", "רִבִּי", "אָבוּנָא", "בְשֵׁם", "רַב", "יִרְמְיָה.", "יוֹסֵי", "בֶּן", "יוֹעֶזֶר", "אִישׁ", "צְרֵידָה", "וְיוֹסֵי", "בֶן", "יוֹחָנָן", "אִישׁ", "יְרוּשָׁלֵם", "גָּזְרוּ", "טוּמְאָה", "עַל", "אֶרֶץ", "הַעַמִּים", "וְעַל", "כְּלֵי", "זְכוּכִית.", "רִבִּי", "יוֹסֵי", "אָמַר.", "רִבִּי", "יְהוּדָה", "בַּר", "טַבַּי.", "רִבִּי", "יוֹנָה", "אָמַר.", "יְהוּדָה", "בַּר", "טַבַּי", "וְשִׁמְעוֹן", "בֶּן", "שֶׁטַח", "גָּזְרוּ", "עַל", "כְּלֵי", "מַתָּכוֹת", "וְהִלֵּל", "וְשַׁמַּי", "גָּזְרוּ", "עַל", "טַהֲרַת", "יָדַיִים.", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן", "בְּשֵׁם", "רִבִּי", "לֵוִי.", "כָּךְ", "הָיְתָה", "הֲלָכָה", "בְּיָדָם", "וּשְׁכָחוּהָ.", "וְעָמְדוּ", "הַשְּׁנִיִים", "וְהִסְכִּימוּ", "עַל", "דַּעַת", "הָרִאשׁוֹנִים.", "לְלַמְּדָךְ.", "כָּל", "דָּבָר", "שֶׁבֵּית", "דִּין", "נוֹתְנִין", "אֶת", "נַפְשָׁם", "עָלָיו", "סוֹף", "שֶׁהוּא", "מִתְקַיֵים", "בְּיָדָם", "כְּמַה", "שֶׁנֶּאֱמַר", "לְמֹשֶׁה", "מִסִּינַי.", "וְאַתְיָיא", "כַּמָאן", "דָּמַר", "רִבִּי", "מָנָא", "כִּי", "לֹא", "דָּבָר", "רֵק", "הוּא", "מִכֶּם", "כִּי", "הוּא", "חַיֵּיכֶם.", "וְאִם", "רֵק", "הוּא.", "מִכֶּם.", "לָמָּה.", "שֶׁאֵין", "אַתֶּם", "יְגֵיעִין", "בּוֹ.", "כִּי", "הוּא", "חַיֵּיכֶם.", "אֵימָתַי", "הוּא", "חַיֵּיכֶם", "בְּשָׁעָה", "שֶׁאַתֶּם", "יְגֵיעִין", "בּוֹ."]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution5.drop 26).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rebbi-abuna» then decide ((attribution5.drop 28).take 2 = ["רִבִּי", "אָבוּנָא"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution5.drop 31).take 2 = ["רַב", "יִרְמְיָה."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution5.drop 51).take 3 = ["רִבִּי", "יוֹסֵי", "אָמַר."]) else
  if p = «yehudah-b-tabbai» then decide ((attribution5.drop 54).take 4 = ["רִבִּי", "יְהוּדָה", "בַּר", "טַבַּי."]) else
  if p = «rabbi-yonah» then decide ((attribution5.drop 58).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «hillel» then decide ((attribution5.drop 71).take 1 = ["וְהִלֵּל"]) else
  if p = «shammai» then decide ((attribution5.drop 72).take 1 = ["וְשַׁמַּי"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution5.drop 77).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן"]) else
  if p = «rabbi-levi» then decide ((attribution5.drop 83).take 2 = ["רִבִּי", "לֵוִי."]) else
  if p = «moses» then decide ((attribution5.drop 111).take 1 = ["לְמֹשֶׁה"]) else
  if p = «mana-torah-study» then decide ((attribution5.drop 116).take 2 = ["רִבִּי", "מָנָא"]) else
  false

theorem possible (f l : Nat) :
    (participant «rav-zera» = true ∧
     participant «rebbi-abuna» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «yehudah-b-tabbai» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «hillel» = true ∧
     participant «shammai» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-levi» = true ∧
     participant «moses» = true ∧
     participant «mana-torah-study» = true) ∧
    (renewal «yose-b-yoezer» «yose-b-yochanan» «shimon-b-shetach» f l ↔ f+2≤l) := by
  refine ⟨by decide, ?_⟩
  simp [renewal]
  constructor
  · rintro ⟨t,a,b⟩; omega
  · intro h; exact ⟨f+1,by omega,by omega⟩

theorem uniqueGap (f l : Nat)
    (h : renewal «yose-b-yoezer» «yose-b-yochanan» «shimon-b-shetach» f l) :
    (participant «rav-zera» = true ∧
     participant «rebbi-abuna» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «yehudah-b-tabbai» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «hillel» = true ∧
     participant «shammai» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-levi» = true ∧
     participant «moses» = true ∧
     participant «mana-torah-study» = true) ∧
    ((∀ i j, f<i → i<l → f<j → j<l → i=j) ↔ l=f+2) := by
  refine ⟨by decide, ?_⟩
  rw [(possible f l).2] at h
  constructor
  · intro k; specialize k (f+1) (l-1); omega
  · intros; omega

end Talmud.GlassReenactment
