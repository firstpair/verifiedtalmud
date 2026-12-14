import VerifiedTalmud.Catalog
/-! 123b:14–15. Rods, poles, the thick end of the bolt and the mortar: four topics. Rabbi Elazar is taken to be the Amora Rabbi Elazar ben Pedat. The flags mark arranging and removing the rods. The mishna says neither overrides Shabbat, which Rabbi Elazar dates to before utensils were permitted. -/
namespace Talmud.RodsAndPolesBeforeUtensilsWerePermitted
open Catalog

def paragraph14 : List String := ["אמר", "ר'", "אלעזר", "קנין", "ומקלות", "גלוסטרא", "ומדוכה", "כולן", "קודם", "התרת", "כלים", "נשנו"]
def paragraph15 : List String := ["קנין", "דתנן", "לא", "סידור", "הקנין", "ולא", "נטילתן", "דוחה", "את", "השבת"]

def words : List String := paragraph14 ++ paragraph15
abbrev earlyMishnayot : List String := ["rods", "poles", "bolt", "mortar"]
abbrev handlingOverrides (arranging removing : Bool) : Bool := !(arranging || removing)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 3 = ["אלעזר", "קנין", "ומקלות"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 9 = ["קנין", "ומקלות", "גלוסטרא", "ומדוכה", "כולן", "קודם", "התרת", "כלים", "נשנו"]) ∧
    (earlyMishnayot.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a r : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 14).take 8 = ["לא", "סידור", "הקנין", "ולא", "נטילתן", "דוחה", "את", "השבת"]) ∧
    (handlingOverrides true r = false ∧ handlingOverrides a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.RodsAndPolesBeforeUtensilsWerePermitted
