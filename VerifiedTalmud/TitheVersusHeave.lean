import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TitheVersusHeave
open Catalog
set_option autoImplicit false

def foods (p : Person) (t h g : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (t ∧ ¬h ∧ (g → t))

def attribution10 : List String := ["רִבִּי", "בִּיסְנָא", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "כֹּהֶנֶת", "שֶׁזִּינָת", "אוֹכֶלֶת", "בְּמַעֲשֵׂר.", "וְלֹא", "מַתְנִיתָא", "הִיא.", "בַּת", "כֹּהֵן", "מִן", "הַתְּרוּמָה.", "הָא", "בְמַעֲשֵׂר", "אוֹכֶלֶת.", "כְּמָאן", "דְּאָמַר.", "אֵין", "נוֹתְנִין", "מַעֲשֵׂר", "לִכְהוּנָּה.", "אָמַר", "רִבִּי", "נָסָא.", "מִילֵּיהוֹן", "דְּרַבָּנִן", "פְּלִיגִין.", "דְאָמַר", "רִבִּי", "הִילָא", "שִׁמְעוֹן", "בֶּן", "יוֹסִינָא", "בְשֵׁם", "רַב", "הוֹשַׁעְיָה.", "כֹּהֵן", "שֶׁבָּא", "עַל", "גְּרוּשָׁה", "וְהוֹלִיד", "בֶּן", "וּמֵת", "הָאָב.", "בְּתוֹךְ", "שְׁלֹשִׁים", "הַבֶּן", "חַיָּיב", "לִפְדוֹת", "אֶת", "עַצְמוֹ.", "לְאַחַר", "שְׁלֹשִׁים", "יוֹם", "חֲזָקָה", "שֶׁפְּדָייוֹ", "אָבִיו.", "וְאִם", "לָאֲחֵרִים", "הוּא", "פוֹדֶה", "לֹא", "כָּל", "שֶׁכֵּן", "בְּנוֹ."]

def participant (p : Person) : Bool :=
  if p = «rebbi-bisna» then decide ((attribution10.drop 0).take 2 = ["רִבִּי", "בִּיסְנָא"]) else
  if p = «rebbi-nasa» then decide ((attribution10.drop 28).take 2 = ["רִבִּי", "נָסָא."]) else
  if p = «rabbi-ila-jerusalem» then decide ((attribution10.drop 34).take 2 = ["רִבִּי", "הִילָא"]) else
  if p = «rebbi-simeon-b-yosina» then decide ((attribution10.drop 36).take 3 = ["שִׁמְעוֹן", "בֶּן", "יוֹסִינָא"]) else
  if p = «rav-hoshaya» then decide ((attribution10.drop 40).take 2 = ["רַב", "הוֹשַׁעְיָה."]) else
  false

theorem separate (t h g : Prop) (x : foods «rabbi-yehoshua-b-levi» t h g) : (participant «rebbi-bisna» = true ∧
     participant «rebbi-nasa» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rebbi-simeon-b-yosina» = true ∧
     participant «rav-hoshaya» = true) ∧
    (¬(t → h) ∧ ¬(¬h → ¬t)) := by
  refine ⟨by decide, ?_⟩
  unfold foods at *
  grind

theorem distribution (t h : Prop) (x : foods «rabbi-yehoshua-b-levi» t h False) : (participant «rebbi-bisna» = true ∧
     participant «rebbi-nasa» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rebbi-simeon-b-yosina» = true ∧
     participant «rav-hoshaya» = true) ∧
    (foods «rabbi-yehoshua-b-levi» t h True ∧ ¬(t → False)) := by
  refine ⟨by decide, ?_⟩
  unfold foods at *
  grind

end Talmud.TitheVersusHeave
