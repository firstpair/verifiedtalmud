import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FourthFigure
open Catalog
set_option autoImplicit false

/- Reconstruct the exposition that takes "fourth" as following
   the three named servants. Keep their individual order unspecified. -/
def order (observer member : Person) (position messenger : Nat) :=
  observer = «nebuchadnezzar» ∧ member = «abed-nego» ∧
  1 ≤ position ∧ position ≤ 3 ∧ messenger = 4

def attribution15 : List String := ["אָמַר", "רִבִּי", "לֵוִי.", "כָּל", "הַמְנַחֵשׁ", "סוֹפוֹ", "לָבוֹא", "עָלָיו.", "וּמַה", "טַעַם.", "כִּי", "לֹא", "נַחַשׁ", "בְּיַעֲקֹב.", "כִּי", "לוֹ", "נַחַשׁ.", "אָמַר", "רִבִּי", "אָחָא", "בַּר", "זְעִירָא.", "כָּל", "מִי", "שֶׁאֵינוֹ", "מְנַחֵשׁ", "מְחִיצָתוֹ", "לִפְנִים", "כְּמַלְאֲכֵי", "הַשָּׁרֵת.", "וּמַה", "טַעַם.", "כָּעֵת", "יֵאָמֵר", "לְיַעֲקֹב", "וּלְיִשְׂרָאֵל", "מַה", "פָּעַל", "אֵל.", "אָמַר", "רִבִּי", "חֲנִינָא", "בְרֵיהּ", "דְּרִבִּי", "אַבָּהוּ.", "כִּבְחֲצִי", "יָמָיו", "שֶׁל", "עוֹלָם", "הָיָה", "אוֹתוֹ", "רָשָׁע", "עוֹמֵד.", "מַה", "טַעַמֵיהּ.", "כָּעֵת", "יֵאָמֵר", "לְיַעֲקֹב", "וּלְיִשְׂרָאֵל", "מַה", "פָּעַל", "אֵל.", "אָמַר", "רִבִּי", "יִרְמְיָה", "בֶּן", "אֶלְעָזָר.", "עֲתִידָה", "בַת", "קוֹל", "לִהְיוֹת", "מְפוֹצֶצֶת", "בְּאֳהָלֵי", "צַדִּיקִים", "וְאוֹמֶרֶת.", "כָּל", "מִי", "שֶׁפָּעַל", "עִם", "אֵל", "יָבוֹא", "וְיִטּוּל", "שְׂכָרוֹ.", "רִבִּי", "בֶרֶכְיָה", "בְשֵׁם", "רִבִּי", "אַבָּא", "בַּר", "כַּהֲנָא.", "עָתִיד", "הַקָּדוֹשׁ", "בָּרוךְ", "הוּא", "לַעֲשׂוֹת", "מְחִיצָתָן", "שֶׁלַּצַּדִּיקִים", "לִפְנִים", "מִמְחִיצָתָן", "שֶׁלְּמַלְאֲכֵי", "הַשָּׁרֵת.", "וּמַלְאֲכֵי", "הַשָּׁרֵת", "שׁוֹאֲלִין", "אוֹתָן", "וְאוֹמְרִים", "לָהֶן.", "מַה", "פָּעַל", "אֵל.", "מַה", "הוֹרָה", "לָכֶם", "הַקָּדוֹשׁ", "בָּרוךְ", "הוּא.", "אָמַר", "רִבִּי", "לֵוִי", "בַּר", "חַיוּתָא.", "וְלֹא", "כְבָר", "עָשָׂה", "כֵן", "בְּעוֹלָם", "הַזֶּה.", "הַהוּא", "דִכְתִיב", "עָנֵה", "נְבוּכַדְנֶצַּר", "וְאָמַר", "הָא", "אֲנָא", "חָזֵי", "גּוּבְרִין", "אַרְבְּעָה", "שְׁרַיִין", "מַהְלְכִין", "בְּגוֹ", "נוּרָא", "וַחֲבל", "לָא", "אִיתַי", "בְּהוֹן.", "וּמַה", "תַלְמוּד", "לוֹמַר", "וַחֲבל", "לָא", "אִיתַי", "בְּהוֹן.", "אֶלָּא", "מְלַמֵּד", "שֶׁהָיוּ", "סְרִיסִים", "וְנִתְרַפּוּ.", "וְרֵיוֵיהּ", "דִּי", "קַדְמִיתָה", "אֵין", "כָּתוּב", "כָּאן.", "אֶלָּא", "וְרֵיוֵיהּ", "דִּי", "רְבִיעָאָה.", "הֵן", "הָיוּ", "מְכַבְּשִׁין", "לָפָנָיו", "אֶת", "הָאוֹר.", "דָּמֵי", "לְבַר", "אֱלָהִין.", "אָמַר", "רְאוּבֵן.", "בְּאוֹתָהּ", "שָׁעָה", "יָרַד", "מַלְאָךְ", "וּסְטָרוֹ", "לְהַהוּא", "רְשִׁיעָא", "עַל", "פִּיו.", "אֲמַר", "לֵיהּ.", "תַּקֵּין", "מִילֶּיךָ.", "וּבַר", "אִית", "לֵיהּ.", "חָזַר", "וָמַר.", "בְּרִיךְ", "אֱלָהֲהוֹן", "דִּי", "שַׁדְרַךְ", "מֵישַׁךְ", "וַעֲבֵד", "נְגוֹ.", "דִּי", "שְׁלַח", "בְּרֵיהּ", "לֵית", "כְּתִיב", "כָּאן.", "אֶלָּא", "דִּי", "שְׁלַח", "מַלְאֲכֵהּ", "וְשֵׁיזִיב", "לְעַבְדוֹהִי", "דִּי", "הִתְרְחִיצוּ", "עֲלוֹהִי."]

def participant (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((attribution15.drop 1).take 2 = ["רִבִּי", "לֵוִי."]) else
  if p = «jacob» then decide ((attribution15.drop 13).take 1 = ["בְּיַעֲקֹב."]) else
  if p = «aha-bar-zeira» then decide ((attribution15.drop 18).take 4 = ["רִבִּי", "אָחָא", "בַּר", "זְעִירָא."]) else
  if p = «rebbi-hananiah-b-rebbi-abbahu» then decide ((attribution15.drop 40).take 5 = ["רִבִּי", "חֲנִינָא", "בְרֵיהּ", "דְּרִבִּי", "אַבָּהוּ."]) else
  if p = «rebbi-jeremiah-b-eleazar» then decide ((attribution15.drop 63).take 4 = ["רִבִּי", "יִרְמְיָה", "בֶּן", "אֶלְעָזָר."]) else
  if p = «rabbi-berekhyah» then decide ((attribution15.drop 83).take 2 = ["רִבִּי", "בֶרֶכְיָה"]) else
  if p = «rebbi-abba-b-kahana» then decide ((attribution15.drop 86).take 4 = ["רִבִּי", "אַבָּא", "בַּר", "כַּהֲנָא."]) else
  if p = «rabbi-levi-b-hayyata» then decide ((attribution15.drop 117).take 4 = ["רִבִּי", "לֵוִי", "בַּר", "חַיוּתָא."]) else
  if p = «rebbi-reuben» then decide ((attribution15.drop 176).take 2 = ["אָמַר", "רְאוּבֵן."]) else
  if p = «hananiah-of-daniel» then decide ((attribution15.drop 199).take 1 = ["שַׁדְרַךְ"]) else
  if p = «mishael-of-daniel» then decide ((attribution15.drop 200).take 1 = ["מֵישַׁךְ"]) else
  if p = «daniel» then decide ((attribution15.drop 129).take 3 = ["עָנֵה", "נְבוּכַדְנֶצַּר", "וְאָמַר"]) else
  false

theorem consequence (p m : Nat) (h : order «nebuchadnezzar» «abed-nego» p m) :
    (participant «rabbi-levi» = true ∧
     participant «jacob» = true ∧
     participant «aha-bar-zeira» = true ∧
     participant «rebbi-hananiah-b-rebbi-abbahu» = true ∧
     participant «rebbi-jeremiah-b-eleazar» = true ∧
     participant «rabbi-berekhyah» = true ∧
     participant «rebbi-abba-b-kahana» = true ∧
     participant «rabbi-levi-b-hayyata» = true ∧
     participant «rebbi-reuben» = true ∧
     participant «hananiah-of-daniel» = true ∧
     participant «mishael-of-daniel» = true ∧
     participant «daniel» = true) ∧
    (p < m ∧ m - p ≤ 3 ∧ m ≠ 1) := by
  refine ⟨by decide, ?_⟩
  have := h.2.2
  omega

theorem exact_distance (k : Nat) :
    (participant «rabbi-levi» = true ∧
     participant «jacob» = true ∧
     participant «aha-bar-zeira» = true ∧
     participant «rebbi-hananiah-b-rebbi-abbahu» = true ∧
     participant «rebbi-jeremiah-b-eleazar» = true ∧
     participant «rabbi-berekhyah» = true ∧
     participant «rebbi-abba-b-kahana» = true ∧
     participant «rabbi-levi-b-hayyata» = true ∧
     participant «rebbi-reuben» = true ∧
     participant «hananiah-of-daniel» = true ∧
     participant «mishael-of-daniel» = true ∧
     participant «daniel» = true) ∧
    ((∃ p m, order «nebuchadnezzar» «abed-nego» p m ∧ m-p = k) ↔
    1 ≤ k ∧ k ≤ 3) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨p,m,h,e⟩
    have := h.2.2
    omega
  · intro h
    exact ⟨4-k,4,⟨rfl,rfl,by omega⟩,by omega⟩

theorem count_alone :
    (participant «rabbi-levi» = true ∧
     participant «jacob» = true ∧
     participant «aha-bar-zeira» = true ∧
     participant «rebbi-hananiah-b-rebbi-abbahu» = true ∧
     participant «rebbi-jeremiah-b-eleazar» = true ∧
     participant «rabbi-berekhyah» = true ∧
     participant «rebbi-abba-b-kahana» = true ∧
     participant «rabbi-levi-b-hayyata» = true ∧
     participant «rebbi-reuben» = true ∧
     participant «hananiah-of-daniel» = true ∧
     participant «mishael-of-daniel» = true ∧
     participant «daniel» = true) ∧
    (∃ p m : Nat, 1 ≤ p ∧ p ≤ 4 ∧ 1 ≤ m ∧ m ≤ 4 ∧ p ≠ m ∧
      m < p ∧ ¬order «nebuchadnezzar» «abed-nego» p m) := by
  refine ⟨by decide, ?_⟩
  exact ⟨2,1,by decide,by decide,by decide,by decide,by decide,by decide,
    fun h => by have := h.2.2.2.2; omega⟩

end Talmud.FourthFigure
